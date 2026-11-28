// Enumerate the componentwise-minimal gap vectors of four-progression-free sets.
// A node represents gaps >= lower, with the coordinates outside 'free' fixed.
// An AP at lower persists until one of its internal gaps increases. Branch on
// the first such gap that increases, freezing its predecessors. The children
// partition all possible repairs. Dominance pruning keeps their minimal points.
#include <algorithm>
#include <array>
#include <numeric>
#include <chrono>
#include <cstdio>
#include <csignal>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Gaps = std::vector<int>;
using Clock = std::chrono::steady_clock;

namespace {
volatile std::sig_atomic_t interrupted = 0;
void request_checkpoint(int) { interrupted = 1; }
}

bool below(const Gaps& a, const Gaps& b) {
    for (size_t i = 0; i < a.size(); ++i)
        if (a[i] > b[i]) return false;
    return true;
}

// Each block indexes, for each gap position, the candidates satisfying the
// eight most common thresholds. Larger thresholds are checked on survivors.
class DominanceIndex {
    static constexpr int thresholds = 8;
    struct Block {
        std::vector<std::array<uint64_t,thresholds>> fits;
        std::vector<Gaps> rows;
        uint64_t alive=0;
        explicit Block(size_t dimensions) : fits(dimensions) {}
    };
    std::vector<Block> blocks;
    size_t live=0,stored=0;
    void append(const Gaps& row) {
        if (blocks.empty() || blocks.back().rows.size()==64) blocks.emplace_back(row.size());
        Block& b=blocks.back();
        const uint64_t flag=uint64_t{1} << b.rows.size();
        for (size_t i=0; i<row.size(); ++i)
            for (int value=row[i]; value<=thresholds; ++value) b.fits[i][value-1] |= flag;
        b.alive |= flag;
        b.rows.push_back(row);
        ++live; ++stored;
    }

public:
    size_t size() const { return live; }

    std::vector<Gaps> rows() const {
        std::vector<Gaps> result;
        result.reserve(live);
        for (const auto& b : blocks)
            for (uint64_t mask=b.alive;mask;mask&=mask-1)
                result.push_back(b.rows[__builtin_ctzll(mask)]);
        return result;
    }

    // Caller already ruled out a previous row below the new one.
    void insert(const Gaps& row) {
        for (auto& b : blocks) {
            uint64_t mask=b.alive;
            for (size_t i=0;i<row.size() && mask;++i) {
                if (row[i]>1) mask &= ~b.fits[i][std::min(row[i]-1,8)-1];
            }
            while (mask) {
                auto j=__builtin_ctzll(mask);
                if (below(row,b.rows[j])) { b.alive &= ~(uint64_t{1}<<j); --live; }
                mask &= mask-1;
            }
        }
        append(row);
        if (stored>2*live+1024) {
            auto active=rows();
            blocks.clear(); live=stored=0;
            for (const auto& entry : active) append(entry);
        }
    }

    bool dominates(const Gaps& query) const {
        // Gaps of size one impose the strongest filter and cost just a word AND.
        std::array<size_t,20> order;
        size_t count=0;
        for (int pass=0; pass<2; ++pass)
            for (size_t i=0; i<query.size(); ++i)
                if (query[i]<=thresholds && (query[i]==1)==(pass==0)) order[count++]=i;
        for (const auto& b: blocks) {
            uint64_t mask=b.alive;
            for (size_t j=0; j<count && mask; ++j) {
                const size_t i=order[j];
                mask &= b.fits[i][query[i]-1];
            }
            while (mask) {
                if (below(b.rows[__builtin_ctzll(mask)],query)) return true;
                mask &= mask-1;
            }
        }
        return false;
    }
};

class Frontier {
    int n, hole_limit;
    Gaps gaps, positions, index;
    DominanceIndex seen;
    struct Node { Gaps lower; unsigned free; int holes; };
    std::vector<Node> pending;
    uint64_t nodes = 0;
    Clock::time_point last = Clock::now();

    // Return -1 when no AP exists. A zero mask is an unrepairable AP.
    int obstruction(unsigned free) {
        std::fill(index.begin(), index.end(), -1);
        positions[0] = 1;
        for (int i = 1; i < n; ++i) positions[i] = positions[i-1] + gaps[i-1];
        for (int i = 0; i < n; ++i) index[positions[i]] = i;
        int best = -1, smallest = n;
        for (int i = 0; i+3 < n; ++i) {
            for (int j = i+1; j+2 < n; ++j) {
                int d = positions[j]-positions[i];
                int end = positions[i]+3*d;
                if (end > positions.back()) break;
                int l = index[end];
                if (l < 0 || index[end-d] < 0) continue;
                unsigned mask = free & (((1u << (l-i))-1) << i);
                if (!mask) return 0;
                int size = __builtin_popcount(mask);
                if (size < smallest) { smallest = size; best = mask; }
            }
        }
        return best;
    }

    void visit(unsigned free, int holes) {
        ++nodes;
        if ((nodes & 0xffff) == 0 && Clock::now()-last > std::chrono::seconds(30)) {
            std::cerr << "n=" << n << " nodes=" << nodes << " candidates=" << seen.size() << std::endl;
            last = Clock::now();
        }
        if (seen.dominates(gaps)) return;
        int mask = obstruction(free);
        if (mask < 0) {
            seen.insert(gaps);
            return;
        }
        if (holes == hole_limit) return;
        const size_t start=pending.size();
        while (mask) {
            int i = __builtin_ctz(static_cast<unsigned>(mask));
            ++gaps[i];
            pending.push_back({gaps,free,holes+1});
            --gaps[i];
            free &= ~(1u << i);
            mask &= mask-1;
        }
        std::reverse(pending.begin()+start,pending.end());
    }

    void save(const std::string& path) const {
        std::ofstream out(path+".tmp");
        out << "frontier-v1 " << n << ' ' << nodes << ' ' << pending.size() << ' ' << seen.size() << '\n';
        for (const auto& item : pending) {
            out << item.free << ' ' << item.holes;
            for (int g : item.lower) out << ' ' << g;
            out << '\n';
        }
        for (const auto& row : seen.rows()) {
            for (int g : row) out << g << ' ';
            out << '\n';
        }
        out.close();
        if (!out || std::rename((path+".tmp").c_str(),path.c_str())!=0)
            throw std::runtime_error("failed to save search checkpoint");
    }

    void restore(const std::string& path) {
        std::ifstream in(path);
        if (!in) { pending.push_back({gaps,(1u<<(n-1))-1,0}); return; }
        std::string version;
        int size;
        size_t nstack,ncandidates;
        if (!(in >> version >> size >> nodes >> nstack >> ncandidates) || version!="frontier-v1" || size!=n)
            throw std::runtime_error("invalid search checkpoint");
        auto readGaps = [&]() {
            Gaps row(n-1);
            for (auto& value : row)
                if (!(in >> value) || value<1 || value>hole_limit+1)
                    throw std::runtime_error("bad checkpoint gap");
            if (std::accumulate(row.begin(),row.end(),0)>n-1+hole_limit)
                throw std::runtime_error("checkpoint span outside search bound");
            return row;
        };
        for (size_t i=0;i<nstack;++i) {
            unsigned free; int holes;
            if (!(in >> free >> holes)) throw std::runtime_error("truncated checkpoint");
            auto row=readGaps();
            if (free >= (1u<<(n-1)) || holes != std::accumulate(row.begin(),row.end(),1-n))
                throw std::runtime_error("invalid checkpoint node");
            pending.push_back({std::move(row),free,holes});
        }
        for (size_t i=0;i<ncandidates;++i) {
            auto row=readGaps();
            if (!seen.dominates(row)) seen.insert(row);
        }
        std::cerr << "resumed n=" << n << " nodes=" << nodes << std::endl;
    }

public:
    explicit Frontier(int size) : n(size), hole_limit(n*(n-1)*(n-2)/6),
        gaps(n-1,1), positions(n), index(n+hole_limit+1,-1) {}

    bool run(const std::string& output) {
        const auto checkpoint=output+".checkpoint";
        restore(checkpoint);
        auto saved=Clock::now();
        while (!pending.empty()) {
            if (interrupted) {
                save(checkpoint);
                std::cerr << "paused n=" << n << " nodes=" << nodes << std::endl;
                return false;
            }
            Node next=std::move(pending.back());
            pending.pop_back();
            gaps=std::move(next.lower);
            visit(next.free,next.holes);
            if ((nodes&0x3fff)==0 && Clock::now()-saved>std::chrono::minutes(5)) {
                save(checkpoint);
                saved=Clock::now();
            }
        }
        auto minima=seen.rows();
        std::sort(minima.begin(), minima.end());
        std::ofstream out(output);
        if (!out) throw std::runtime_error("cannot open output");
        int shortest = n+hole_limit, longest = 0;
        for (const auto& g : minima) {
            Gaps reverse(g.rbegin(),g.rend());
            if (!std::binary_search(minima.begin(),minima.end(),reverse))
                throw std::runtime_error("reflection check failed");
            gaps=g;
            if (obstruction((1u << (n-1))-1)>=0)
                throw std::runtime_error("four-term progression in output");
            int span = positions.back();
            shortest=std::min(shortest,span);
            longest=std::max(longest,span);
            for (size_t i=0; i<g.size(); ++i) out << (i ? " " : "") << g[i];
            out << '\n';
        }
        out.close();
        if (!out) throw std::runtime_error("output write failed");
        std::remove(checkpoint.c_str());
        std::cout << "n=" << n << " frontier=" << minima.size() << " shortest=" << shortest
                  << " longest=" << longest << " nodes=" << nodes << std::endl;
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc!=3) { std::cerr << "usage: gap_frontier N OUTPUT\n"; return 2; }
    int n=std::stoi(argv[1]);
    if(n<2 || n>20) { std::cerr << "supported N is 2 through 20\n"; return 2; }
    std::signal(SIGINT, request_checkpoint);
    std::signal(SIGTERM, request_checkpoint);
    std::signal(SIGHUP, request_checkpoint);
    return Frontier(n).run(argv[2]) ? 0 : 75;
}

// Exact branch and bound for the division scores. Input from sharpen.py.
// Bounds are enforced at run time, including those for all signed products.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

using I = std::int64_t;
using U = std::uint64_t;
using std::vector;
using std::pair;

static void check(bool b) {
    if (!b) throw std::runtime_error("invalid witness or internal bound");
}

struct Search {
    U mask = 0;
    int n = 0;
    I high = 0;
    I top = 0, bottom = 1;
    I attaining = 0;
    I visits = 0;
    vector<pair<int,I>> links[32];
    vector<int> strides[32];
    void visit(int i, U word, I upper, I cost) {
        ++visits;
        if ((upper-high)*bottom <= top*cost) return;
        if (i == n) {
            check(cost > 0);
            top = upper-high;
            bottom = cost;
            attaining = static_cast<I>(word);
            return;
        }
        // Fix bit 0 to zero by complement symmetry.
        for (int b = 0; b < (i == 0 ? 1 : 2); ++b) {
            U next = word | (U(b)<<i);
            I rest = upper;
            for (auto [j,c] : links[i]) {
                bool mismatch = ((next>>j)&1) != U(b);
                if (mismatch != (c < 0)) rest -= 2*std::abs(c);
            }
            I pay = cost;
            for (int d : strides[i]) {
                U w = 0;
                for (int t = i-5*d; t <= i; t += d) w = 2*w+((next>>t)&1);
                if (!((mask>>w)&1)) ++pay;
            }
            visit(i+1,next,rest,pay);
        }
    }

    void solve() {
        int r,count;
        std::cin >> r >> n >> high >> count;
        check(std::cin && 0 <= r && r < 60 && 6 <= n && n <= 31);
        check(0 <= count && count <= 1000 && -1000000000000LL <= high && high < 0);
        for (int w = 0; w < 32; ++w) check(((mask>>w)^(mask>>(63-w)))%2 == 0);
        I amp = 0;
        for (int k = 0; k < count; ++k) {
            int i,j;
            I c;
            std::cin >> i >> j >> c;
            check(std::cin && 0 <= i && i < j && j < n);
            check(-1000000000 <= c && c <= 1000000000);
            links[j].emplace_back(i,c);
            amp += std::abs(c);
        }
        for (int j = 0; j < n; ++j)
            for (int d = 1; j+5*d < n; ++d)
                if ((r+j)%d == 0) strides[j+5*d].push_back(d);
        // |score| <= 10^12 and cost <= 31*6. All cross products fit int64.
        visit(0,0,amp,0);
        check(top > 0);
        std::cout << mask << ' ' << top << ' ' << bottom << ' ' << attaining
                  << ' ' << visits << std::endl;
    }
};

int main() {
    while (true) {
        Search s;
        if (!(std::cin >> s.mask)) return std::cin.eof() ? 0 : 1;
        s.solve();
    }
}

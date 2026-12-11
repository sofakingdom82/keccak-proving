// SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
// Exhaustively test simultaneous multipliers. Each binary subspace is listed
// once via its echelon basis; a full parent rank certifies every descendant.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <stdexcept>
#include <vector>

constexpr int width=1600, words=width/64;
using Bits=std::array<std::uint64_t,words>;
void add(Bits &dst,const Bits &src,int last=words-1) {
    for(int w=0;w<=last;++w) dst[w]^=src[w];
}
struct Echelon {
    std::array<Bits,width> row{};
    int rank=0;
    bool insert(Bits v) {
        for(int w=words-1;w>=0;--w) {
            while(v[w]) {
                int p=64*w+63-std::countl_zero(v[w]);
                if(!row[p][w]) { row[p]=v; ++rank; return true; }
                add(v,row[p],w);
            }
        }
        return false;
    }
    Bits reduced(Bits v) const {
        for(int w=words-1;w>=0;--w) {
            auto bits=v[w];
            while(bits) {
                int b=63-std::countl_zero(bits), p=64*w+b;
                if(row[p][w]) add(v,row[p],w);
                bits=v[w]&((std::uint64_t(1)<<b)-1);
            }
        }
        return v;
    }
};
struct Test {
    int axes, needed;
    std::vector<std::vector<Bits>> matrices;
    std::vector<long long> reached, full, leaves;
    std::vector<int> minimum;
    std::array<int,10> choice{};
    Test(int n,int q):axes(n),needed(q),matrices(1<<n),reached(q+1),full(q+1),leaves(q+1),minimum(q+1,width){}
    void enumerate(int depth,int last,int pivots,const Echelon &base,int certified) {
        ++reached[depth];
        minimum[depth]=std::min(minimum[depth],base.rank);
        if(certified<0 && base.rank==width) {certified=depth;++full[depth];}
        if(depth==needed) {
            if(certified<0) {
                std::cerr<<"failed rank "<<base.rank<<" for";
                for(int i=0;i<needed;++i) std::cerr<<" "<<choice[i];
                std::cerr<<"\n"; throw std::runtime_error("deficient test subspace");
            }
            ++leaves[certified];return;
        }
        for(int p=last+1;p<=axes-(needed-depth);++p) {
            int free=((1<<p)-1)&~pivots;
            for(int tail=free;;tail=(tail-1)&free) {
                int form=(1<<p)|tail;
                choice[depth]=form;
                if(certified>=0) enumerate(depth+1,p,pivots|(1<<p),base,certified);
                else {
                    auto next=std::make_unique<Echelon>(base);
                    for(auto &row:matrices[form]) {
                        next->insert(row);
                        if(next->rank==width) break;
                    }
                    enumerate(depth+1,p,pivots|(1<<p),*next,-1);
                }
                if(tail==0) break;
            }
        }
    }
};
int main(int argc,char **argv) {
    if(argc!=5) return 2;
    const int n=std::stoi(argv[1]), t=std::stoi(argv[2]), q=std::stoi(argv[3]);
    if(n<16||n>36||t<1||t>9||q<1||q>t) return 2;
    std::ifstream input(argv[4],std::ios::binary);
    if(!input)return 3;
    std::uint64_t mask=0; Bits value;
    std::map<std::uint64_t,Bits> rows;
    while(input.read(reinterpret_cast<char*>(&mask),n>32 ? 8:4)) {
        if(!input.read(reinterpret_cast<char*>(value.data()),sizeof(value))||mask>=(std::uint64_t(1)<<n)||std::popcount(mask)<n-3) return 4;
        if(!rows.emplace(mask,value).second) return 4;
    }
    if(!input.eof()||input.gcount()!=0||int(rows.size())!=1+n+n*(n-1)/2+n*(n-1)*(n-2)/6) return 4;
    auto high=std::make_unique<Echelon>();
    auto all=std::make_unique<Echelon>();
    std::vector<std::uint64_t> faces;
    for(auto &[key,row]:rows) {
        all->insert(row);
        if(std::popcount(key)>=n-2) high->insert(row);
        if(std::popcount(key)==n-2) faces.push_back(key);
    }
    std::cout<<"dimension "<<n<<" degree "<<n-3<<" rank "<<all->rank<<" high "<<high->rank<<std::endl;
    if(all->rank!=width) return 5;
    Test test(t,q);
    std::map<std::uint64_t,Bits> reduced;
    for(auto &[key,row]:rows)
        if(std::popcount(key)==n-3) reduced[key]=high->reduced(row);
    for(int c=1;c<(1<<t);++c) {
        for(auto s:faces) {
            Bits combined{};
            for(unsigned x=s&c;x;x&=x-1) add(combined,reduced.at(s^(x&-x)));
            test.matrices[c].push_back(combined);
        }
    }
    test.enumerate(0,-1,0,*high,-1);
    for(int i=0;i<=q;++i)
        std::cout<<"depth "<<i<<" visited "<<test.reached[i]<<" minimum_rank "<<test.minimum[i]
                 <<" first_full "<<test.full[i]<<" certified_leaves "<<test.leaves[i]<<"\n";
}

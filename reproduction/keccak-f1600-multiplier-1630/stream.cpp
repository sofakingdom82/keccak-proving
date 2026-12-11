// SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
// Stream affine slices of full Keccak-f[1600]. The only retained ANF masks
// omit at most three axes. Low and high subset transforms commute.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>

#include "permutation4.hpp"

void transform(State *table, unsigned count) {
    for(unsigned step=1;step<count;step*=2)
        for(unsigned block=0;block<count;block+=2*step)
            for(unsigned j=0;j<step;++j)
                for(int lane=0;lane<25;++lane) table[block+step+j][lane]^=table[block+j][lane];
}

int main(int argc,char **argv) {
    if(argc!=4) return 2;
    const unsigned axes=std::stoul(argv[1]), low=std::stoul(argv[2]);
    if(axes<16||axes>30||low<8||low>18||low>=axes) return 2;
    static_assert(std::endian::native==std::endian::little);
    static_assert(sizeof(State)==200);
    FourStates zero{};
    permutation(zero);
    if(zero[0][0]!=0xf1258f7940e1dde7ULL || zero[24][2]!=0xeaf1ff7b5ceca249ULL) return 3;
    const unsigned tiles=1u<<(axes-low), tileSize=1u<<low;
    std::vector<unsigned> selected;
    for(unsigned x=0;x<tileSize;++x) if(std::popcount(x)+3>=low) selected.push_back(x);
    std::vector<State> bank(tiles*selected.size());
    const auto start=omp_get_wtime();
    #pragma omp parallel
    {
        std::vector<State> local(tileSize);
        #pragma omp for schedule(static)
        for(unsigned tile=0;tile<tiles;++tile) {
            const unsigned off=tile*tileSize;
            for(unsigned j=0;j<tileSize;j+=4) {
                FourStates a{};
                a[0]=Four{off+j,off+j+1,off+j+2,off+j+3};
                a[1]=Four{2,2,2,2};
                permutation(a);
                for(unsigned lane=0;lane<25;++lane)
                    for(unsigned t=0;t<4;++t) local[j+t][lane]=a[lane][t];
            }
            transform(local.data(),tileSize);
            for(unsigned s=0;s<selected.size();++s) bank[s*tiles+tile]=local[selected[s]];
        }
    }
    #pragma omp parallel for schedule(static)
    for(unsigned s=0;s<selected.size();++s) transform(bank.data()+s*tiles,tiles);
    // Every smaller initial cube appears as an exact restriction at high axes zero.
    for(unsigned dim=std::max(low,std::max(16u,axes-3));dim<=axes;++dim) {
        auto filename=std::string(argv[3])+std::to_string(dim)+".bin";
        std::ofstream out(filename,std::ios::binary);
        unsigned count=0;
        for(unsigned high=0;high<(1u<<(dim-low));++high)
            for(unsigned s=0;s<selected.size();++s) {
                std::uint32_t mask=(high<<low)+selected[s];
                if(std::popcount(mask)+3<dim) continue;
                out.write(reinterpret_cast<const char*>(&mask),sizeof(mask));
                out.write(reinterpret_cast<const char*>(bank[s*tiles+high].data()),sizeof(State));
                ++count;
            }
        out.close();
        if(!out) return 4;
        std::cout<<dim<<" axes, "<<count<<" coefficient rows\n";
    }
    std::cout<<"seconds "<<omp_get_wtime()-start<<"\n";
}

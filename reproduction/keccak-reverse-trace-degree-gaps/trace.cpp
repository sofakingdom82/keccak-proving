#include "reverse.hpp"
static int cubic() {
  constexpr int rows=1664,width=25;
  Word seed=0xd296ca5ee17d27a9ULL;
  std::vector<Word> matrix(rows*width);
  std::vector<Word*> selected;
  for(int i=0; i<rows; ++i) {
    State x=random_state(seed),d[3];
    for (auto &v:d) v=random_state(seed);
    State sum{};
    for(int m=0; m<8; ++m) {
      State y=x;
      for(int k=0;k<3;++k) if(m&(1<<k)) combine(y,d[k]);
      combine(sum,step(y,23));
    }
    auto *row=matrix.data()+i*width;
    std::copy(sum.begin(),sum.end(),row);
    selected.push_back(row);
  }
  return exact_rank(selected,width,8);
}

static int high() {
  constexpr int axes=16, points=1<<axes,width=23*25;
  Word seed=0x2dfe1b4a9e63c571ULL;
  State offset=random_state(seed),d[axes];
  for (auto &v:d) v=random_state(seed);
  std::vector<Word> matrix(size_t(points)*width);
  for(int m=0; m<points; ++m) {
    State x=offset;
    for(int k=0;k<axes;++k) if(m&(1<<k)) combine(x,d[k]);
    for(int r=23;r>=0;--r) {
      x=step(x,r);
      if(r<23) std::copy(x.begin(),x.end(),matrix.data()+size_t(m)*width+25*r);
    }
  }
  for(int jump=1;jump<points;jump*=2)
    for(int base=0;base<points;base+=2*jump)
      for(int j=0;j<jump;++j) {
        auto *low=matrix.data()+size_t(base+j)*width;
        add(low+size_t(jump)*width,low,0,width);
      }
  std::vector<Word*> rows;
  for(unsigned m=0;m<points && rows.size()<width*64+128;++m)
    if(std::popcount(m)>=7) rows.push_back(matrix.data()+size_t(m)*width);
  assert(rows.size()==width*64+128);
  return exact_rank(rows,width,8);
}

int main(int argc,char **argv) {
  if(argc==2 && std::string_view(argv[1])=="cubic") return cubic()==1600?0:1;
  int a=cubic();
  std::printf("Last inverse boundary, third differences: rank %d / 1600\n",a);
  std::fflush(stdout);
  int b=high();
  std::printf("23 earlier boundaries, degree 7 and above: rank %d / 36800\n",b);
  return (a==1600 && b==36800)?0:1;
}

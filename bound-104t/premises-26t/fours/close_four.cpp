// Enumerate complementary square pairs directly in bounded sum intervals.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using I=std::int64_t;
static I root(I n) {
    assert(n>=0); I u=static_cast<I>(std::sqrt(static_cast<double>(n)));
    while(u*u>n) --u;
    while((u+1)*(u+1)<=n) ++u;
    return u;
}
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    I floor=std::stoll(argv[1]),cap=std::stoll(argv[2]);
    if(floor<=2*cap || floor>=4*cap || cap>6000000000000LL) return 2;
    I low=root(floor-2*cap),high=root(2*cap);
    std::set<std::array<I,4>> fours;
    I triples=0,reps=0;
    for(I start=floor;start<=4*cap;start+=50000000) {
        I end=std::min<I>(start+50000000,4*cap+1);
        std::vector<std::pair<I,I>> pairs;
        for(I u=low;u*u*2<end;++u) {
            I a=u*u;
            I v0=std::max(u,root(start-a-1)+1),v1=std::min(high,root(end-1-a));
            for(I v=v0;v<=v1;++v) pairs.emplace_back(a+v*v,a);
        }
        std::sort(pairs.begin(),pairs.end()); reps+=pairs.size();
        for(size_t i=0;i<pairs.size();++i)
        for(size_t j=i+1;j<pairs.size() && pairs[i].first==pairs[j].first;++j)
        for(size_t k=j+1;k<pairs.size() && pairs[i].first==pairs[k].first;++k) {
            ++triples;
            I s=pairs[i].first;
            for(int mask=0;mask<8;++mask) {
                I x=mask&1?s-pairs[i].second:pairs[i].second;
                I y=mask&2?s-pairs[j].second:pairs[j].second;
                I z=mask&4?s-pairs[k].second:pairs[k].second;
                if((x+y-z)%2) continue;
                I a=(x+y-z)/2;
                std::array<I,4> f{a,x-a,y-a,s-x-y+a};
                std::sort(f.begin(),f.end());
                if(f[0]<=0 || f[3]>cap || std::adjacent_find(f.begin(),f.end())!=f.end()) continue;
                for(int n=0;n<4;++n) for(int m=n+1;m<4;++m) {
                    I sum=f[n]+f[m],r=root(sum); assert(r*r==sum);
                }
                fours.insert(f);
            }
        }
    }
    for(auto f:fours) std::cout<<"four "<<f[0]<<" "<<f[1]<<" "<<f[2]<<" "<<f[3]<<"\n";
    std::cout<<"representations "<<reps<<" triples "<<triples<<" fours "<<fours.size()<<"\n";
}

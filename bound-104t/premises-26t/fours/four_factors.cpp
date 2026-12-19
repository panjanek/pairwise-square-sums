// For fixed largest h=u+v, factor j*(h-j) to recover both smaller h values.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <map>
#include <set>
#include <string>
#include <vector>
using I=std::int64_t;
static I root(I n) {
    I r=static_cast<I>(std::sqrt(static_cast<double>(n)));
    while(r*r>n) --r;
    while((r+1)*(r+1)<=n) ++r;
    return r;
}
static std::vector<I> divisors(I n) {
    std::vector<I> d{1};
    for(I i=2;i*i<=n;++i) {
        if(n%i) continue;
        size_t size=d.size(); I m=1;
        do { n/=i; m*=i; for(size_t t=0;t<size;++t) d.push_back(m*d[t]); } while(n%i==0);
    }
    if(n>1) { size_t size=d.size(); for(size_t t=0;t<size;++t) d.push_back(n*d[t]); }
    return d;
}
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    I floor=std::stoll(argv[1]),cap=std::stoll(argv[2]);
    if(floor<=2*cap || floor>=4*cap || cap>6000000000000LL) return 2;
    I L=root(floor-2*cap),H=root(2*cap),K=H-L;
    if(K>65000) return 2;
    I low=1+root(std::max<I>(0,2*floor-K*K-1)),high=2*H;
    if(low<=0 || high<low) return 2;
    std::vector<std::vector<I>> centers,jdiv;
    for(I i=low;i<=high;++i) centers.push_back(divisors(i));
    for(I j=0;j<=K*K/(4*low);++j) jdiv.push_back(divisors(std::max<I>(1,j)));
    for(I h=low;h<=high;++h) {
        std::map<I,std::set<I>> lower;
        for(I j=1;h-2*j>=low && 4*j*(h-j)<=K*K;++j) {
            I product=j*(h-j);
            for(I a:jdiv[j]) for(I b:centers[h-j-low]) {
                I u=a*b;
                if(u*u>product) continue;
                I v=product/u,k=v-u,k2=v+u;
                if(k2>K || (h-k)%2 || (h-2*j-k2)%2) continue;
                I p=(h-k)/2,t=(h-2*j-k2)/2,s=(h*h+k*k)/2;
                if(p<L || t<L || h-p>H || h-2*j-t>H || s<floor || s>4*cap) continue;
                assert(p*p+(h-p)*(h-p)==s && t*t+(h-2*j-t)*(h-2*j-t)==s);
                lower[k].insert(t*t);
            }
        }
        for(auto& row:lower) {
            I k=row.first,s=(h*h+k*k)/2,p=(h-k)/2;
            auto& others=row.second;
            for(auto i=others.begin();i!=others.end();++i) for(auto j=std::next(i);j!=others.end();++j)
                std::cout<<s<<" "<<p*p<<" "<<*i<<" "<<*j<<"\n";
        }
    }
}

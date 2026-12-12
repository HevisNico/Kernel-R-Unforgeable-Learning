// Emit tuples only. The decoder never uses this generator.
#include <iostream>
#include <random>
#include <cstdint>
#include <cstdlib>

// Use the same explicit bounded draw on every standard library.
static int draw(std::mt19937 &rng, std::uint32_t n){
    std::uint64_t product;
    do{
        product = std::uint64_t(rng()) * n;
    }while(std::uint32_t(product) < (std::uint32_t(0) - n) % n);
    return int(product >> 32);
}
int main(int argc, char **argv){
    int n = argc > 1 ? std::atoi(argv[1]) : 30;
    if(n < 9 || n > 63) return 1;
    std::mt19937 gen(argc > 2 ? std::atoi(argv[2]) : 1741);
    std::cout << n << " " << 100*n*n << "\n";
    for(int i=0; i<100*n*n; ++i){
        unsigned long long used=0;
        for(int j=0; j<9;){
            int x = draw(gen,n);
            if((used>>x)&1) continue;
            used |= 1ULL<<x;
            std::cout << x << (++j==9 ? '\n' : ' ');
        }
    }
}

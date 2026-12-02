# Ranks (PARI ellrank) and saturation at primes <= 100 for the four curves of Theorem 1.
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
curves = {
 "c=2 (4,2): Y^2=S^3-20S^2+68S": [0,-20,0,68,0],
 "c=6 (4,2): Y^2=S^3-60S^2+1188S": [0,-60,0,1188,0],
 "(3,2) even n: Y^2+Y=y^3-y": [0,0,1,-1,0],
 "(3,2) odd n: Y^2=X^3-4X+4": [0,0,0,-4,4],
}
for name,a in curves.items():
    E = pari.ellinit(a)
    r = pari.ellrank(E)
    print("==", name); print(" ellrank [lower, upper, sha2rank, points]:", r)
    print(" torsion:", pari.elltors(E)); 
    try: print(" identify:", pari.ellidentify(E)[0][0])
    except Exception as e: print(" identify n/a")
    sat = pari.ellsaturation(E, r[3], 100) if len(r[3]) else []
    print(" saturated gens (p<=100):", sat)

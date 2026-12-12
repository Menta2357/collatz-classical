# Cruce de coeficiente con el mapa abreviado. Un control finito, sin premisas de convergencia.
def primer_cruce(n):
    x, p, q, b = n, 1, 1, 0
    for k in range(1,136):
        if x % 2:
            p, b, x = 3*p, 3*b+q, (3*x+1)//2
        else:
            x //= 2
        q *= 2
        if q*x != p*n + b:
            raise ArithmeticError((n, k))
        if p < q:
            return k
    raise ArithmeticError(("Falta cruce", n))
if __name__ == "__main__":
    clocks = [primer_cruce(n) for n in range(2,100000)]
    print(len(clocks), max(clocks), clocks.index(max(clocks))+2, clocks.count(max(clocks)))

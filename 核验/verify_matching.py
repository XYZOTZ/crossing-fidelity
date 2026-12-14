from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb, isclose, prod, sqrt
from pathlib import Path


def picks(k):
    return list(product((0, 1), repeat=k))


def read(row, side):
    return tuple(row[i][s] for i, s in enumerate(side))


def valid(rows, sides):
    return all(len({read(row, t) for row in rows}) == len(rows) for t in sides)


def complete(rows, dims):
    # 带来源标记的字母用 2*x+b 编号。
    sides = picks(len(dims))
    full = set()
    for row, swaps in product(rows, sides):
        full.add(tuple(tuple(2*pair[s ^ b]+(s ^ b) for b in (0,1))
                       for pair, s in zip(row, swaps, strict=True)))
    assert len(full) == (2**len(dims))*len(rows)
    seen = {read(row, sides[0]) for row in full}
    for word in product(*(range(2*d) for d in dims)):
        if word not in seen:
            full.add(tuple((v,v) for v in word))
    assert len(full) == prod(2*d for d in dims) and valid(full, sides)
    for row in rows:
        assert tuple((2*a,2*b+1) for a,b in row) in full
    return full


def partial_tables(dims, maximum=None):
    sides = picks(len(dims))
    universe = list(product(*(list(product(range(d),repeat=2)) for d in dims)))
    codes = [tuple(read(row, s) for s in sides) for row in universe]
    clashes = [{j for j,other in enumerate(codes) if any(a == b for a,b in zip(c,other,strict=True))}
               for c in codes]
    # 遍历所有合法子集。用记录编号的递增顺序消除重复。
    sizes = Counter()
    families = []
    def visit(chosen, candidates):
        size = len(chosen)
        sizes[size] += 1
        if maximum is None:
            families.append(frozenset(chosen))
        rows = [universe[i] for i in chosen]
        complete(rows, dims)
        if size == maximum:
            return
        for i in sorted(candidates):
            visit(chosen+(i,), {j for j in candidates - clashes[i] if j > i})
    visit((), set(range(len(universe))))
    report = dict(dimensions=dims, numbers_by_size=dict(sorted(sizes.items())), tests=sum(sizes.values()))
    if maximum is None:
        whole = [x for x in families if len(x) == prod(dims)]
        impossible = [x for x in families if not any(x <= y for y in whole)]
        report["no_completion_in_original_dimensions"] = len(impossible)
        if impossible:
            example = min(impossible, key=lambda x:(len(x),sorted(x)))
            report["example"] = [universe[i] for i in sorted(example)]
    return report


def matching_by_augmentation(edges):
    adjacency = defaultdict(list)
    for left,right in edges:
        adjacency[left].append(right)
    matches = {}
    def augment(a, seen):
        for b in adjacency[a]:
            if b in seen:
                continue
            seen.add(b)
            if b not in matches or augment(matches[b], seen):
                matches[b] = a
                return True
        return False
    for a in adjacency:
        augment(a, set())
    return len(matches)


def double_star():
    base = [(0,1),(0,2),(1,0),(2,0)]
    ranks = []
    for n in range(1, 8):
        # 直接建立 n 份记录，在二部图中逐条寻找增广路径。
        direct = matching_by_augmentation(zip(*word, strict=True) for word in product(base, repeat=n))
        calculated = sum(comb(n,j)*2**min(j,n-j) for j in range(n+1))
        assert direct == calculated
        ranks.append(direct)
    assert ranks[:2] == [2,6]
    return dict(maximum_matchings=ranks, limiting_squared_rate=8, relative_mass="2/3")


def averaging():
    # 直接建立有理数张量所有坐标，在每一个位置替换一次求和。
    count = 0
    for y,x in [((1,1,0), (1,2,4)), ((1,-1), (2,3)), ((1,1), (1,1)), ((2,0),(1,1))]:
        yy,xx,xy = sum(v*v for v in y),sum(v*v for v in x),sum(u*v for u,v in zip(y,x,strict=True))
        cosine2 = Fraction(xy**2,xx*yy)
        for b,k in [(1,1),(1,3),(1,5),(2,2),(2,3)]:
            scale = Fraction(yy,xy)**b
            sq = 0
            for w in product(range(len(x)),repeat=b*k):
                ideal = prod(y[i] for i in w)
                total = sum(prod(x[z] if j//b == i else y[z] for j,z in enumerate(w))
                            for i in range(k))
                sq += (scale*total/k-ideal)**2
            assert sq/yy**(b*k) == (cosine2**(-b)-1)/k
            count += 1
    return dict(exact_rational_cases=count)


def phase_geometry():
    # 采用有理数构造夹角余弦，在边界和非对称维度上直接核验。
    count = interior = endpoints = 0
    for a,b in product(range(1,9),repeat=2):
        s = a*a+b*b
        for x,y in product(range(0,3*(a+b)+2),repeat=2):
            u,v = Fraction(x,3),Fraction(y,3)
            fail = max(u,v) < a+b and u*u+v*v < 2*s
            lo = max(Fraction(-1), (u*u-s)/(2*a*b))
            hi = min(Fraction(1), (s-v*v)/(2*a*b))
            assert fail == (lo < hi)
            if fail:
                c = (lo+hi)/2
                assert -1 < c < 1 and u*u < s+2*a*b*c and v*v < s-2*a*b*c
            elif max(u,v) >= a+b:
                endpoints += 1
            else:
                delta = (u*u-v*v)/2
                assert -s < delta < s
                assert s+delta <= u*u and s-delta <= v*v
                interior += 1
            count += 1
    # 用独立搜索核对正方形的解析最优值。
    for j in range(142):
        r = j/100
        def cost(t):
            return 4*sqrt(1-sqrt(2)*t+t*t)+2*r*t
        low,high = 0,1
        for _ in range(100):
            left,right = (2*low+high)/3,(low+2*high)/3
            if cost(left) < cost(right):
                high = right
            else:
                low = left
        estimate = (4-cost((low+high)/2))/(2*sqrt(2))
        assert isclose(estimate,sqrt(2)-(r+sqrt(4-r*r))/2,abs_tol=2e-14)
    return dict(budget_pairs=count, impossible=count-interior-endpoints, shifted=interior,
                full_cut=endpoints, direct_optimizations=142,
                exponent_at_one=sqrt(2)-(1+sqrt(3))/2)


def pauli_identity():
    # 三个二元量子位上取全部图态与相位门组合，不做浮点近似。
    # 保存未归一化向量。按顺序 X^a Z^b 表示 Weyl 算子。
    n = 3
    dim = 2**n
    edges = list(combinations(range(n),2))
    def apply(a,b,v):
        return [(-1)**(((z^a)&b).bit_count())*v[z^a] for z in range(dim)]
    def inner(x,y):
        return sum(a.conjugate()*b for a,b in zip(x,y,strict=True))
    tested = nonreal = total = 0
    for flags,phases in product(picks(len(edges)),product(range(4),repeat=n)):
        def coefficient(z):
            quadratic = sum(f*(z>>i&1)*(z>>j&1) for (i,j),f in zip(edges,flags,strict=True))
            return (1j)**((2*quadratic+sum(p*(z>>i&1) for i,p in enumerate(phases)))%4)
        v = [coefficient(z) for z in range(dim)]
        subgroup = set()
        result = [0j]*dim
        for a,b in product(range(dim),repeat=2):
            acted = apply(a,b,v)
            # 直接求 |v><v| 在 Weyl 基中的系数，再施加受控算子。
            coeff = sum(((-1)**((z&b).bit_count()))*v[z^a]*v[z].conjugate()
                        for z in range(dim))/dim
            assert coeff == inner(acted,v)/dim
            output = [coeff*z for z in acted]
            assert output == [0j]*dim or output == v
            if coeff:
                subgroup.add((a,b))
                nonreal += int(coeff.imag != 0)
                result = [x+y for x,y in zip(result,output,strict=True)]
            total += 1
        assert len(subgroup) == dim and result == [dim*z for z in v]
        assert all((a^c,b^d) in subgroup for (a,b),(c,d) in product(subgroup,repeat=2))
        tested += 1
    return dict(stabilizer_states=tested, pauli_coefficients=total, nonreal=nonreal)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请保留 Python 断言。")
    report = dict(two_pairs=partial_tables((2,2)), mixed_pairs=partial_tables((2,3)),
                  three_pairs_up_to_three_rows=partial_tables((2,2,2),3))
    for key,value in report.items():
        print(key,value,flush=True)
    for task in (double_star,averaging,phase_geometry,pauli_identity):
        report[task.__name__] = task()
        print(task.__name__,report[task.__name__],flush=True)
    Path(__file__).with_name("matching-results.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False)+"\n",encoding="utf-8")

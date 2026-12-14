from collections import defaultdict
from itertools import product, combinations, permutations
import json
from math import prod, comb
from pathlib import Path
from random import Random


def shifted(o, i):
    return tuple(v + int(j == i) for j, v in enumerate(o))


def incidence(tiles):
    # 直接按接线关系建表，不使用证明中的译码顺序。
    k = len(tiles[0])
    checks = defaultdict(dict)
    for t, o in enumerate(tiles):
        for i in range(k):
            y = shifted(o, i)
            assert i not in checks[y]
            checks[y][i] = t
    return dict(checks)


def enumerate_boundary(tiles, main, check, permutations_by_port, info_sets):
    k = len(tiles[0])
    checks = incidence(tiles)
    columns = [(y, i) for y in checks for i in range(k) if i not in checks[y]]
    extensions = []
    for conn in checks.values():
        free = [i for i in range(k) if i not in conn]
        table = defaultdict(list)
        for row in check:
            table[tuple(row[i] for i in conn)].append(tuple(row[i] for i in free))
        extensions.append(table)
    words = set()
    for rows in product(main, repeat=len(tiles)):
        inside = [tuple(permutations_by_port[t*k+i][rows[t][i]] for i, t in conn.items())
                  for conn in checks.values()]
        for ends in product(*(ext[part] for part, ext in zip(inside, extensions, strict=True))):
            word = sum(ends, ())
            assert word not in words, "同一边界对应多组内部赋值"
            words.add(word)
    expected = len(check)**(len(checks) - len(tiles))
    assert len(words) == expected
    for basis in info_sets:
        comp = [h for h, (_, i) in enumerate(columns) if i not in basis]
        assert prod(len({w[j] for w in words}) for j in comp) == expected
        assert len({tuple(w[j] for j in comp) for w in words}) == expected
    return len(words)


def exhaust_small():
    # 三块表的接线图含环，独立遍历九条内部边上的所有二元置换。
    tiles = [(1,0,0), (0,1,0), (0,0,1)]
    parity = [(a,b,a^b) for a,b in product(range(2), repeat=2)]
    copy = [(i,i,i) for i in range(2)]
    controlled = [(a,a,b) for a,b in product(range(2), repeat=2)]
    controlled_dual = [(a,a,0) for a in range(2)]
    cases = [(parity, copy, [(0,1),(0,2),(1,2)]),
             (copy, parity, [(0,),(1,),(2,)]),
             (controlled, controlled_dual, [(0,2),(1,2)])]
    records = []
    for main, check, bases in cases:
        count, size = 0, 0
        for perms in product(((0,1),(1,0)), repeat=9):
            size += enumerate_boundary(tiles, main, check, perms, bases)
            count += 1
        records.append(dict(relabellings=count, boundaries=size, projections=len(bases)*count))
    return records


def nonadditive_example():
    pi = [(0,1,2), (1,0,2), (1,2,0)]
    table = [(a,b,pi[b][a],b) for a,b in product(range(3), repeat=2)]
    across = defaultdict(set)
    for a,b,c,d in table:
        across[a,c].add((b,d))
    # 一个真包含可排除所有逐坐标重标号后的阿贝尔子群表。
    assert across[0,0] < across[2,2]
    info = [(0,1),(1,2),(2,3),(0,3)]
    for i, j in info:
        assert len({(r[i], r[j]) for r in table}) == 9
    tiles = [(1,0,0,0), (0,1,0,0)]
    relabel = list(permutations(range(3)))
    total = 0
    # 在每条边循环改变字母表，包含不保持原有坐标关系的置换。
    for i in range(len(relabel)):
        perms = [relabel[(i+j)%6] for j in range(8)]
        total += enumerate_boundary(tiles, table, table, perms, info)
    return dict(words=table, relabellings=len(relabel), boundaries=total, projections=24)


def check_affine_system():
    # 两个位置各持有一个三元数，另两个位置持有和与差。三元置换均是仿射的。
    tiles = list(product(range(2), repeat=4))
    checks = incidence(tiles)
    index = {(y,i): 4*b+i for b,y in enumerate(checks) for i in range(4)}
    n = len(index)
    rows = []
    def equation(cols, weights, constant):
        v = [0]*(n+1)
        for i, w in zip(cols, weights, strict=True):
            v[i] = w % 3
        v[-1] = constant % 3
        return v

    def rank3(data):
        pivots = {}
        for row in data:
            x = row.copy()
            for j in range(n):
                if x[j] == 0:
                    continue
                if j not in pivots:
                    pivots[j] = [(v*x[j])%3 for v in x]
                    break
                x = [(v-x[j]*p)%3 for v,p in zip(x, pivots[j], strict=True)]
            else:
                assert not x[-1]
        return len(pivots)

    h = [(1,1,-1,0), (1,-1,0,-1)]
    for y in checks:
        for weights in h:
            rows.append(equation([index[y,i] for i in range(4)], weights, 0))
    rng = Random(20261214)
    count = 0
    for attempt in range(9):
        full = rows.copy()
        for o in tiles:
            scale = [rng.choice([1,2]) if attempt else 1 for _ in range(4)]
            offset = [rng.randrange(3) if attempt else 0 for _ in range(4)]
            for weights in h:
                full.append(equation([index[shifted(o,i),i] for i in range(4)],
                                     [a*b for a,b in zip(scale,weights,strict=True)],
                                     sum(a*b for a,b in zip(offset,weights,strict=True))))
        assert rank3(full) == len(full)
        for basis in combinations(range(4),2):
            pins = [equation([index[y,i]], [1], rng.randrange(3))
                    for y, conn in checks.items() for i in range(4) if i not in conn and i not in basis]
            assert len(full)+len(pins) == n and rank3(full+pins) == n
            count += 1
    return dict(tiles=len(tiles), checks=len(checks), variables=n, incoming=n-len(full),
                rank_trials=count, seed=20261214)


def check_modular_projection():
    # 对一个真实三元编码执行张量幂截断，按标量逐项检验两种展开的整数恒等式与整除性。
    # 所有数同时乘 D^B 后进入整数格，所以下面只需整数运算。
    n, b, q, ell, u = 6, 1, 4, 2, 2
    scale = 2**b
    rng = Random(42)
    total = 0
    for run in range(48):
        y = [scale*int((a+b0-c) % 3 == (a-b0-d) % 3 == 0)
             for a,b0,c,d in (tuple(rng.randrange(3) for _ in range(4)) for _ in range(n))]
        if run % 3 == 0:
            y[run % n] = scale
        l = [rng.randint(-2,2) for _ in range(n)]
        w = [a-e for a,e in zip(y,l,strict=True)]
        g = [2**(q+b)*rng.randint(-4,4) for _ in range(n)]
        z = [a-e for a,e in zip(w,g,strict=True)]
        direct = sum(prod(l[i] if flag else w[i] for i,flag in enumerate(flags))
                     for flags in product((0,1), repeat=n) if sum(flags) <= ell)
        retained = 0
        for tags in product((0,1,2), repeat=n):
            j = tags.count(0)
            if j > ell or tags.count(2) > u:
                continue
            c = (-1)**(ell-j)*comb(n-j-1,ell-j)
            retained += c*prod((y,z,g)[tag][i] for i,tag in enumerate(tags))
        assert (direct-retained) % (2**((q+b)*(u+1))) == 0
        total += 1
    return dict(tests=total, n=n, denominator_bits=b, congruence_bits=q,
                small_cutoff=ell, divisible_cutoff=u, residual_exponent=(q+b)*(u+1)-n*b)


def check_inner_products():
    # 两个二元端口的主表，三处校验，四条独立内部边。遍历全部带符号置换。
    words = list(product(range(2), repeat=4))
    a = [sum((k+1)*v for k,v in enumerate(w))**2 - 15 for w in words]
    b = [2*w[0]-w[1]+3*w[2]*w[3] + 1 for w in words]
    rotations = [(perm, signs) for perm in permutations((0,1))
                 for signs in product((-1,1),repeat=2)]
    def dot(x,y):
        return sum(u*v for u,v in zip(x,y,strict=True))
    total = [0,0,0]
    for gs in product(rotations,repeat=4):
        x, y = [0]*4,[0]*4
        for k,w in enumerate(words):
            i,j,h,l = [g[0][bit] for g,bit in zip(gs,w,strict=True)]
            # 中间校验要求 j=h，两端校验把 i,l 复制到外部。
            if j == h:
                sign = prod(g[1][bit] for g,bit in zip(gs,w,strict=True))
                x[2*i+l] += sign*a[k]
                y[2*i+l] += sign*b[k]
        total = [total[0]+dot(x,x), total[1]+dot(x,y), total[2]+dot(y,y)]
    count = len(rotations)**4
    initial = [dot(a,a),dot(a,b),dot(b,b)]
    assert [n*2**4 for n in total] == [count*n*2**3 for n in initial]
    return dict(signed_permutation_cases=count, input_gram=initial, summed_output_gram=total)


def check_block_alphabet():
    # 四个二元位置中任取两个。单份无四行二元正交表，合并两份后用四元域求值。
    pairs = list(combinations(range(4),2))
    def valid(rows):
        return all(len({(r[i],r[j]) for r in rows}) == len(rows) for i,j in pairs)
    tables = list(combinations(list(product((0,1),repeat=4)),4))
    assert not any(map(valid, tables))
    # 四元域以 z^2=z+1 表示。乘 z 在编码 (0,1,z,1+z) 上的作用如下。
    by_z = (0,2,3,1)
    words = [(a, b, a ^ b, a ^ by_z[b]) for a,b in product(range(4),repeat=2)]
    assert valid(words)
    return dict(binary_tables=len(tables), binary_solutions=0, two_copy_size=len(words), projections=len(pairs))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请保留 Python 断言。")
    results = {}
    for task in (exhaust_small, nonadditive_example, check_affine_system,
                 check_inner_products, check_block_alphabet, check_modular_projection):
        results[task.__name__] = task()
        print(task.__name__,results[task.__name__],flush=True)
    Path(__file__).with_name("network-results.json").write_text(
        json.dumps(results, indent=2, ensure_ascii=False)+"\n",encoding="utf-8")

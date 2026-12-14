from collections import defaultdict
from itertools import permutations, product
from math import lcm, prod, isqrt
import json
from pathlib import Path


def factor(n):
    primes = []
    p = 2
    while p <= isqrt(n):
        while n % p == 0:
            primes.append(p)
            n //= p
        p += 1
    if n > 1:
        primes.append(n)
    return tuple(primes)


def split_digits(word, radices, dual):
    result = []
    for v, block in zip(word, radices, strict=True):
        digits = []
        # 对偶端按相反进制读取低位，再放回主表的端口顺序。
        for p in reversed(block) if dual else block:
            v, digit = divmod(v, p)
            digits.append(digit)
        assert v == 0
        result.extend(reversed(digits) if dual else digits)
    return tuple(result)


def all_subgroups(group, moduli):
    # 从平凡子群开始，每次加入一个新生成元，并列出全部不同的闭包。
    positions = {item: j for j,item in enumerate(group)}
    addition = [[positions[tuple((x+y) % n for x, y, n in zip(a, b, moduli, strict=True))]
                 for b in group] for a in group]
    cyclic = set()
    for x in range(1, len(group)):
        orbit = {0}
        y = x
        while y != 0:
            orbit.add(y)
            y = addition[y][x]
        cyclic.add(frozenset(orbit))
    known = {frozenset({0})}
    pending = list(known)
    while pending:
        h = pending.pop()
        for k in cyclic:
            if k <= h:
                continue
            augmented = frozenset(addition[u][v] for u in h for v in k)
            if augmented not in known:
                pending.append(augmented)
                known.add(augmented)
    return known


def free_set(words, order, dims):
    # 按实际前缀统计延续数，不调用子群大小公式。
    choices = set()
    buckets = [words]
    for j in order:
        refined = []
        branches = set()
        for bucket in buckets:
            parts = defaultdict(list)
            for row in bucket:
                parts[row[j]].append(row)
            branches.add(len(parts))
            refined.extend(parts.values())
        if branches == {dims[j]}:
            choices.add(j)
        else:
            assert branches == {1}, (branches, order, j)
        buckets = refined
    assert len(buckets) == len(words)
    assert prod(dims[j] for j in choices) == len(words)
    return choices


def flatten_binary_rank(words, left, right):
    # 直接对零一矩阵在二元域上消元。子群码的非零块互不相交，故也给出复数秩。
    row_data = defaultdict(int)
    columns = {}
    for w in words:
        r = tuple(w[i] for i in left)
        c = tuple(w[i] for i in right)
        row_data[r] |= 1 << columns.setdefault(c, len(columns))
    distinct = set(row_data.values())
    assert sum(row.bit_count() for row in distinct) == len(columns)
    pivots = {}
    for mask in row_data.values():
        while mask:
            k = mask.bit_length() - 1
            if k not in pivots:
                pivots[k] = mask
                break
            mask ^= pivots[k]
    assert len(pivots) * len(words) == len(row_data) * len(columns)
    return len(pivots)


def check_group(moduli):
    group = list(product(*(range(n) for n in moduli)))
    size = len(group)
    period = lcm(*moduli)
    radices = tuple(map(factor, moduli))
    dims = sum(radices, ())
    blocks = []
    offset = 0
    for ps in radices:
        blocks.append(tuple(range(offset, offset+len(ps))))
        offset += len(ps)
    primal = [split_digits(x, radices, False) for x in group]
    dual = [split_digits(x, radices, True) for x in group]
    assert len(set(primal)) == len(set(dual)) == size == prod(dims)
    ortho = [{j for j, y in enumerate(group)
              if sum(a*b*(period//n) for a, b, n in zip(x, y, moduli, strict=True)) % period == 0}
             for x in group]
    codes = all_subgroups(group, moduli)
    sites = tuple(range(len(moduli)))
    cut_count = order_count = 0
    prefixes = 0
    for h in codes:
        annihilator = frozenset(set.intersection(*(ortho[k] for k in h)))
        assert len(h) * len(annihilator) == size
        assert annihilator in codes
        words = [group[j] for j in h]
        target = [primal[j] for j in h]
        check = [dual[j] for j in annihilator]
        cuts = {}
        for bits in product((False, True), repeat=len(sites)):
            subset = frozenset(j for j in sites if bits[j])
            cuts[subset] = flatten_binary_rank(words, sorted(subset), sorted(set(sites)-subset))
            cut_count += 1
        masks = {}
        for site_order in permutations(sites):
            order = sum((blocks[j] for j in site_order), ())
            active = free_set(target, order, dims)
            reverse_active = free_set(check, order[::-1], dims)
            assert reverse_active == set(order) - active, (moduli, h, order)
            sizes = [prod(dims[j] for j in block if j in active) for block in blocks]
            masks[site_order] = sizes
            subset = []
            total = 1
            for j in site_order:
                subset.append(j)
                total *= sizes[j]
                assert total == len({tuple(w[i] for i in subset) for w in words})
                prefixes += 1
            order_count += 1
        for order, factors in masks.items():
            # 正向与反向的投影和等于每道切分的秩积分。比较乘积，避免取对数。
            coeff = masks[order[::-1]]
            lhs, rhs = 1, 1
            for i in range(1, len(order)):
                lhs *= factors[order[i-1]]
                rhs *= coeff[order[i-1]]
                assert lhs == rhs * cuts[frozenset(order[:i])]
    return dict(moduli=moduli, groups=len(codes), orders=order_count, cuts=cut_count, prefixes=prefixes)


def main():
    tests = [(2,)*5, (3,)*4, (4, 4, 2), (4, 2, 2, 2), (8, 4, 2),
             (2, 6, 3), (9, 3, 3), (12, 6, 2), (4, 4, 4), (2, 4), (2, 3, 4, 5)]
    records = []
    for moduli in tests:
        record = check_group(moduli)
        records.append(record)
        print(record, flush=True)
    totals = {key: sum(item[key] for item in records) for key in ("groups","orders","cuts","prefixes")}
    print(totals)
    return {"cases": records, "total": totals}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请保留 Python 断言。")
    report = main()
    Path(__file__).with_name("code-results.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")

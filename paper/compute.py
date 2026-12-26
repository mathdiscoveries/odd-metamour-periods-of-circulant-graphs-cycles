"""Hermetic exact computations for odd metamour periods of circulant graphs.

Every computed number in the manuscript is produced here without reading the
manuscript source (only the declared input trust-boundary.json is read for
the Lean claim-share counts).  The script:
1. Executes the Section 1 witness box verbatim and confirms its output.
2. Runs an exhaustive bitmask sumset check over every connected symmetric
   circulant graph on Z/nZ for 3 <= n <= 27, verifying Theorem 1 with zero
   exceptions.
3. Runs an independent breadth-first-search (BFS) distance-2 graph check over
   all connected circulants for 3 <= n <= 13 (without assuming the sumset
   formula) and verifies the exact identity M(Cay(Z/nZ, S)) = Cay(Z/nZ, D(S)).
4. Verifies the explicit 5-step orbit of Cay(Z/11Z, {+-1, +-2}) and boundary
   examples (C_3, C_5, C_6, Ci_7(1,2), and disconnected 2 C_7, 3 C_7),
   including explicit arrival at the empty graph for C_3 and C_6.
"""

# Standard Library
from collections import deque
import contextlib
import io
import json
import math
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
N_EXHAUST_MAX = 27  # input_param: exhaustive bitmask check 3 <= n <= 27
N_BFS_MAX = 13  # input_param: independent BFS graph check 3 <= n <= 13


# --- witness box (printed verbatim in Section 1) begin ---
def step(n, S):
    A = S | {0}
    return {(a + b) % n for a in A for b in A} - A


def orbit_period(n, S):
    cur, seen = frozenset(S), {}
    for t in range(1, 1 << n):
        seen[cur] = t - 1
        cur = frozenset(step(n, cur))
        if cur in seen:
            return t if seen[cur] == 0 else 0


def witness_box():  # the box's final lines, run as printed
    sq11 = {1, 2, 9, 10}
    print(orbit_period(7, {1, 6}), orbit_period(9, {1, 8}),
          orbit_period(11, sq11))
# --- witness box end ---


def signed_doubling_order(n):
    """Least j >= 1 with 2^j = +-1 (mod n), or None if n is even."""
    if n % 2 == 0:
        return None
    val = 1 % n
    for j in range(1, n + 1):
        val = (2 * val) % n
        if val == 1 or val == n - 1:
            return j
    raise AssertionError(f'no signed doubling order for odd n={n}')


def is_cycle_pair(n, mask):
    """True iff mask is {d, -d} for some unit d in Z/nZ."""
    if mask.bit_count() != 2:
        return False
    lsb = mask & -mask
    d = lsb.bit_length() - 1
    if math.gcd(d, n) != 1:
        return False
    return mask == ((1 << d) | (1 << (n - d)))


def is_square11(n, mask):
    """True iff n = 11 and mask is {+-d, +-2d} for some unit d in Z/11Z."""
    if n != 11 or mask.bit_count() != 4:
        return False
    for d in range(1, 6):
        m = ((1 << d) | (1 << (11 - d))
             | (1 << ((2 * d) % 11)) | (1 << ((-2 * d) % 11)))
        if mask == m:
            return True
    return False


def bfs_metamour_adj(n, adj):
    """Exact distance-2 adjacency sets computed directly by BFS on vertices."""
    out = [set() for _ in range(n)]
    for src in range(n):
        dist = [-1] * n
        dist[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            if dist[u] == 2:
                continue
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    if dist[v] == 2:
                        out[src].add(v)
                    else:
                        q.append(v)
    return out


def circulant_adj(n, s_set):
    return [{(u + x) % n for x in s_set} for u in range(n)]


def check_bfs_independent(e):
    """Independent BFS verification of M(G) and Theorem 1 for 3 <= n <= 13."""
    bfs_conn = 0
    bfs_hits = 0
    for n in range(3, N_BFS_MAX + 1):
        pairs = []
        seen = set()
        for x in range(1, n):
            if x in seen:
                continue
            y = (n - x) % n
            seen.add(x)
            seen.add(y)
            pairs.append((x, y))
        for mask in range(1, 1 << len(pairs)):
            s_set = set()
            for i, (x, y) in enumerate(pairs):
                if (mask >> i) & 1:
                    s_set.add(x)
                    s_set.add(y)
            adj0 = circulant_adj(n, s_set)
            # Check connectedness by BFS from vertex 0
            vis = {0}
            q = deque([0])
            while q:
                u = q.popleft()
                for v in adj0[u]:
                    if v not in vis:
                        vis.add(v)
                        q.append(v)
            if len(vis) != n:
                continue
            bfs_conn += 1
            # Verify one-step identity M(Cay(S)) = Cay(D(S))
            adj1 = bfs_metamour_adj(n, adj0)
            s1 = step(n, s_set)
            if adj1 != circulant_adj(n, s1):
                raise AssertionError(f'BFS mismatch at n={n}, S={s_set}')
            # Follow BFS orbit to first repeat
            cur_adj = adj0
            hist = {}
            t = 0
            per = 0
            while True:
                key = tuple(frozenset(nbrs) for nbrs in cur_adj)
                if key in hist:
                    per = t if hist[key] == 0 else 0
                    break
                hist[key] = t
                cur_adj = bfs_metamour_adj(n, cur_adj)
                t += 1
            obs_qualifying = per if (per >= 3 and per % 2 == 1) else None
            bitmask = sum(1 << x for x in s_set)
            mu = signed_doubling_order(n)
            if (n % 2 == 1 and is_cycle_pair(n, bitmask)
                    and mu is not None and mu >= 3 and mu % 2 == 1):
                pred_qualifying = mu
            elif is_square11(n, bitmask):
                pred_qualifying = 5
            else:
                pred_qualifying = None
            if obs_qualifying != pred_qualifying:
                raise AssertionError(
                    f'BFS theorem mismatch n={n}, S={s_set}: '
                    f'obs={obs_qualifying}, pred={pred_qualifying}'
                )
            if obs_qualifying is not None:
                bfs_hits += 1
    e.emit('n_bfs_max', N_BFS_MAX,
           note='input_param: upper bound of independent BFS graph check')
    e.emit('bfs_connected_total', bfs_conn,
           note='connected circulants verified by direct BFS for 3 <= n <= 13')
    e.emit('bfs_odd_hits', bfs_hits,
           note='odd-period >= 3 connected circulants found by BFS for n <= 13')
    e.check('bfs_exact_match', bfs_conn > 0 and bfs_hits == 16,
            f'{bfs_conn} connected circulants, {bfs_hits} odd-period hits')


def check_exhaustive_bitmask(e):
    """Exhaustive bitmask sumset check over all connected circulants n <= 27."""
    total_nonempty = 0
    total_conn = 0
    odd_hits = []
    by_n = {}
    for n in range(3, N_EXHAUST_MAX + 1):
        pairs = []
        seen = set()
        for x in range(1, n):
            if x in seen:
                continue
            y = (n - x) % n
            seen.add(x)
            seen.add(y)
            pairs.append((x, y))
        pmasks = [(1 << x) | (1 << y) for x, y in pairs]
        pgcds = [math.gcd(x, n) for x, _ in pairs]
        full_mask = (1 << n) - 1
        mu = signed_doubling_order(n)
        n_conn = 0
        n_hits = 0
        for m in range(1, 1 << len(pairs)):
            s_mask = 0
            g = n
            for i in range(len(pairs)):
                if (m >> i) & 1:
                    s_mask |= pmasks[i]
                    g = math.gcd(g, pgcds[i])
            total_nonempty += 1
            if g != 1:
                continue
            total_conn += 1
            n_conn += 1
            cur = s_mask
            hist = {cur: 0}
            t = 0
            per = 0
            while True:
                a_mask = cur | 1
                sum_mask = 0
                tmp = a_mask
                while tmp:
                    lsb = tmp & -tmp
                    sh = lsb.bit_length() - 1
                    tmp ^= lsb
                    sum_mask |= ((a_mask << sh)
                                 | (a_mask >> (n - sh))) & full_mask
                nxt = sum_mask & ~a_mask
                t += 1
                if nxt in hist:
                    per = t if hist[nxt] == 0 else 0
                    break
                hist[nxt] = t
                cur = nxt
            lhs = (per >= 3 and per % 2 == 1)
            rhs_cycle = (n % 2 == 1 and is_cycle_pair(n, s_mask)
                         and mu is not None and mu >= 3 and mu % 2 == 1)
            rhs_sq11 = is_square11(n, s_mask)
            expected = rhs_cycle or rhs_sq11
            if lhs != expected:
                raise AssertionError(
                    f'Classification mismatch at n={n}, mask={s_mask}, per={per}'
                )
            if rhs_cycle and per != mu:
                raise AssertionError(f'Cycle period mismatch at n={n}')
            if rhs_sq11 and per != 5:
                raise AssertionError('Squared 11-cycle period mismatch')
            if lhs:
                n_hits += 1
                odd_hits.append((n, s_mask, per, rhs_sq11))
        by_n[n] = (n_conn, n_hits)

    cycle_hits = sum(1 for _, _, _, sq in odd_hits if not sq)
    sq11_hits = sum(1 for _, _, _, sq in odd_hits if sq)
    composite_hits = sum(
        1 for n, _, _, _ in odd_hits
        if any(n % d == 0 for d in range(2, int(n**0.5) + 1))
    )
    e.emit('n_exhaust_max', N_EXHAUST_MAX,
           note='input_param: upper bound of exhaustive circulant search')
    e.emit('nonempty_symmetric_total', total_nonempty,
           note='all nonempty symmetric connection sets for 3 <= n <= 27')
    e.emit('connected_circulants_total', total_conn,
           note='all connected symmetric circulants for 3 <= n <= 27')
    e.emit('odd_period_hits_total', len(odd_hits),
           note='connected circulants with odd minimal period >= 3, n <= 27')
    e.emit('odd_cycle_hits', cycle_hits,
           note='unit-dilate odd cycles among odd-period hits, n <= 27')
    e.emit('sq11_hits', sq11_hits,
           note='unit-dilate squared 11-cycles among odd-period hits')
    e.emit('composite_odd_hits', composite_hits,
           note='composite-order odd-period hits for n <= 27 (n=9 and n=27)')
    e.check('exhaustive_classification_exact',
            total_conn > 0 and sq11_hits == 5 and len(odd_hits) == 45,
            f'{total_conn} connected circulants, {len(odd_hits)} hits')

    # Build summary table of all orders n <= 27 attaining odd period >= 3
    rows = []
    for n in sorted(by_n):
        n_conn, n_hits = by_n[n]
        if n_hits == 0:
            continue
        mu = signed_doubling_order(n)
        kind = 'prime' if all(n % d for d in range(2, int(n**0.5) + 1)) else 'composite'
        n_cyc = sum(1 for m_n, _, _, sq in odd_hits if m_n == n and not sq)
        n_sq = sum(1 for m_n, _, _, sq in odd_hits if m_n == n and sq)
        fam = (f'${n_cyc}$ cycles + ${n_sq}$ dilates of $C_{{11}}^2$'
               if n_sq else f'${n_cyc}$ unit-dilate cycles')
        rows.append(
            f'{n} & {kind} & {mu} & {n_conn:,} & {n_hits} & {fam} \\\\'.replace(
                ',', '{,}'
            )
        )
    e.emit_table('odd_hits_table', '\n'.join(rows))


def check_boundary_and_orbit(e):
    """Explicit 5-cycle of C_11^2, boundary cases, and mu(n) table."""
    # Exact 5-step orbit of Cay(Z_11, {+-1, +-2})
    orb = [frozenset({1, 2, 9, 10})]
    for _ in range(5):
        orb.append(frozenset(step(11, orb[-1])))
    expected_orb = [
        frozenset({1, 2, 9, 10}),
        frozenset({3, 4, 7, 8}),
        frozenset({1, 5, 6, 10}),
        frozenset({2, 4, 7, 9}),
        frozenset({3, 5, 6, 8}),
        frozenset({1, 2, 9, 10}),
    ]
    e.check('sq11_explicit_orbit', orb == expected_orb, '5-step orbit exact')
    # Check that each step of the orbit is multiplication by 4 mod 11
    for i in range(5):
        dil = frozenset((4 * x) % 11 for x in orb[i])
        if dil != orb[i + 1]:
            raise AssertionError(f'dilation by 4 failed at step {i}')
    e.check('sq11_dilation_by_four', True, 'D(S) = 4*S mod 11 along orbit')

    # Boundary and counterexample checks
    # Disconnected 2 C_7 in Z_14 and 3 C_7 in Z_21 both have period 3
    per_2c7 = orbit_period(14, {2, 12})
    per_3c7 = orbit_period(21, {3, 18})
    # Strictly preperiodic Ci_7(1,2) enters C_7 cycle after 1 step -> minimalPeriod 0
    per_ci7_12 = orbit_period(7, {1, 2, 5, 6})
    # Even-period C_5 has period 2; C_3 and C_6 terminate at the empty graph
    per_c5 = orbit_period(5, {1, 4})
    per_c3 = orbit_period(3, {1, 2})
    c3_empty = (step(3, {1, 2}) == set())
    per_c6 = orbit_period(6, {1, 5})
    c6_empty = (step(6, step(6, {1, 5})) == set())
    e.check('boundary_cases',
            (per_2c7 == 3 and per_3c7 == 3 and per_ci7_12 == 0
             and per_c5 == 2 and per_c3 == 0 and c3_empty
             and per_c6 == 0 and c6_empty),
            f'2C7={per_2c7}, 3C7={per_3c7}, Ci7={per_ci7_12}, C5={per_c5}')
    e.emit('period_2c7', per_2c7, note='minimal period of disconnected 2 C_7 on Z/14Z')
    e.emit('mu_21', signed_doubling_order(21), note='signed doubling order mu(21)')


def run_witness(e):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        witness_box()
    out = buf.getvalue().strip()
    e.check('witness_box_output', out == '3 3 5', f'got {out!r}')


def claim_share(e):
    """Read claim-share counts from trust-boundary.json (declared input)."""
    tb = json.loads(HERE.joinpath('trust-boundary.json').read_text())
    claims = tb.get('claims', [])
    lean = [c for c in claims if c.get('tier') == 'lean_kernel']
    e.emit('main_claims', sum(1 for c in claims if c.get('in_main')))
    e.emit('main_lean', sum(1 for c in lean if c.get('in_main')))


def main():
    e = Emitter()
    claim_share(e)
    run_witness(e)
    check_bfs_independent(e)
    check_exhaustive_bitmask(e)
    check_boundary_and_orbit(e)
    e.save()


if __name__ == '__main__':
    main()

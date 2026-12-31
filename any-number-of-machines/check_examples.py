#!/usr/bin/env python3
"""Exact check of the counterexamples in section 8 of PROOF.md.

Standard library only, integers and fractions only, no floating point.
Run:  python -I check_examples.py        (a few seconds at most)

The cost of a schedule is the sum over all machines of (C - load)^2.

A certificate is a price for each job size and one number `base` such that
        (sum of the prices of S) + base <= (C - load of S)^2          (*)
for EVERY collection S of jobs with these sizes. Adding (*) over the m machines
of any schedule shows that every schedule costs at least
        (sum of the prices of all jobs) + m * base.
"""
from collections import Counter
from fractions import Fraction


def jobs_of(schedule):
    """All jobs of a schedule given as a list of (jobs on a machine, number of such machines)."""
    jobs = Counter()
    for machine, copies in schedule:
        for size in machine:
            jobs[size] += copies
    return jobs


def machines(schedule):
    return sum(copies for _, copies in schedule)


def cost(schedule, C):
    return sum(copies * (C - sum(machine)) ** 2 for machine, copies in schedule)


def lower_bound(price, base, C, jobs, m):
    """Check (*) for every collection of jobs, then return the bound it proves."""
    assert set(price) == set(jobs)
    # The price of S is at most rate * load(S).
    rate = max(Fraction(0), max(Fraction(v, size) for size, v in price.items()))
    # Choose `top` with (top - C)^2 >= rate * top + base and 2 * (top - C) >= rate.
    # Above `top` the square grows faster than rate * load, so (*) holds there.
    top = C
    while (top - C) ** 2 < rate * top + base or 2 * (top - C) < rate:
        top += 1
    # Loads 0..top: best[L] is the largest total price of a collection of load
    # exactly L, any number of copies of each size being allowed.
    best = [None] * (top + 1)
    best[0] = 0
    for load in range(1, top + 1):
        options = [best[load - size] + v for size, v in price.items()
                   if size <= load and best[load - size] is not None]
        if options:
            best[load] = max(options)
    for load, value in enumerate(best):
        assert value is None or value + base <= (C - load) ** 2, "certificate fails"
    return sum(price[size] * n for size, n in jobs.items()) + m * base


def best_makespan_is(C, packing, big=None):
    """The packing has makespan C, and no schedule has a smaller one."""
    assert max(sum(machine) for machine, _ in packing) == C
    jobs, m = jobs_of(packing), machines(packing)
    total = sum(size * n for size, n in jobs.items())
    if big is None:
        # Integer sizes, and the average load is above C - 1.
        assert total > m * (C - 1)
    else:
        # The job `big` has to be alone if the makespan is at most C. The other
        # sizes are multiples of 9, so loads below C are at most `below`.
        assert jobs[big] == 1 and big + min(jobs) > C
        assert all(size % 9 == 0 for size in jobs if size != big)
        below = (C - 1) // 9 * 9
        assert total - big > (m - 1) * below


def removal_example(C, removed, packing, after, price, base):
    """Taking one job away lowers the least cost."""
    jobs, m = jobs_of(packing), machines(packing)
    best_makespan_is(C, packing)
    assert machines(after) == m
    assert jobs_of(after) + Counter([removed]) == jobs      # same jobs, one removed
    low, high = lower_bound(price, base, C, jobs, m), cost(after, C)
    assert low > high
    print(f"m={m}, best makespan {C}: least cost with all jobs >= {low}, "
          f"least cost without one job of size {removed} <= {high}")


def peak_example(C, p, packing, schedule, price, base):
    """A least-squares schedule whose peak contains p and exceeds C + p/2."""
    jobs, m = jobs_of(packing), machines(packing)
    best_makespan_is(C, packing, big=500)
    assert machines(schedule) == m and jobs_of(schedule) == jobs
    low, value = lower_bound(price, base, C, jobs, m), cost(schedule, C)
    assert low == value                                     # so the schedule is optimal
    X = max(sum(machine) for machine, _ in schedule)
    assert any(sum(machine) == X and p in machine for machine, _ in schedule)
    assert 2 * X > 2 * C + p
    print(f"m={m}, best makespan {C}: a schedule of least cost {value} has makespan {X}, "
          f"more than {C} + {p}/2 = {Fraction(2 * C + p, 2)}")


# "Removing a job never lowers the least cost" is false.
removal_example(
    C=43, removed=10,
    packing=[((20, 20), 3), ((11, 32), 8), ((10, 33), 9), ((8, 8, 9, 9, 9), 3)],
    after=[((11, 11, 20), 4), ((10, 32), 8), ((9, 33), 9), ((8, 8, 8, 20), 2)],
    price={8: 0, 9: 2, 10: 1, 11: 0, 20: 8, 32: 7, 33: 6}, base=-7)
removal_example(
    C=40, removed=11,
    packing=[((34, 6), 16), ((27, 11), 6), ((5,) * 8, 2)],
    after=[((34, 5), 16), ((27, 6, 6), 6), ((11, 11, 11, 6), 1), ((11, 11, 6, 6, 6), 1)],
    price={34: 8, 27: 9, 11: 3, 6: 0, 5: 1}, base=-8)
# The same with a removed job of exactly one third of the best makespan.
removal_example(
    C=60, removed=20,
    packing=[((29, 29), 11), ((20, 20, 20), 7), ((6,) + (9,) * 6, 4), ((6, 6, 9, 39), 20)],
    after=[((20, 39), 20), ((6, 6, 9, 9, 29), 22)],
    price={6: 0, 9: 1, 20: 2, 29: 5, 39: 5}, base=-6)

# "The peak is at most C + p/2 for every job p on it" is false.
peak_example(
    C=540, p=81,
    packing=[((500,), 1), ((261, 261), 5), ((108,) * 5, 2), ((81, 153, 153, 153), 3),
             ((81, 81, 81, 297), 9)],
    schedule=[((500, 81), 1), ((81, 153, 297), 9), ((81, 81, 108, 261), 10)],
    price={81: 81, 108: 162, 153: 243, 261: 567, 297: 567, 500: 2410}, base=-810)

print("All examples verified.")

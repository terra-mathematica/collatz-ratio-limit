"""Optional cross-check of the rational walk computation. Outside Lean.

A coefficient recursion, independent of the first-drop grouping, uses
the mean of min(1, product) at just the endpoint of a word. We check the
recursion at every n up to 1500 by integer comparison. The first-drop
calculation and its error interval do not require this identity.
"""

from walk_bounds import scaled_means


def check(n):
    first_drop = scaled_means(n)
    endpoints, means = [1], [1]
    powers = [3**i for i in range(n + 1)]
    for k in range(1, n + 1):
        # 6^k E[min(1, product of k factors)], grouped by number of 2/3.
        mult, endpoint = 1, 0
        for j in range(k + 1):
            endpoint += mult * min(powers[k], powers[k-j] << k)
            mult = mult * (k-j) // (j+1)
        endpoints.append(endpoint)
        total = sum(endpoints[j] * means[k-j] for j in range(1, k+1))
        value, remainder = divmod(total, k)
        if remainder or value != first_drop[k]:
            raise ArithmeticError(f"Mismatch at length {k}")
        means.append(value)
    print("Both integer recursions agree at every horizon through", n)


if __name__ == "__main__":
    check(1500)

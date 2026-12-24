"""All skeleton shapes of order n: a path on a >= 2 vertices plus at least one cycle
(lengths >= 3, nondecreasing)."""
import sys


def cycles(total, least=3):
    if total == 0:
        yield ()
    for c in range(least, total + 1):
        for rest in cycles(total - c, c):
            yield (c, *rest)


def shapes(n):
    return sorted(((a, *cs) for a in range(2, n - 2) for cs in cycles(n - a)), key=lambda s: (len(s), s[1:]))


if __name__ == "__main__":
    for s in shapes(int(sys.argv[1])):
        print(",".join(map(str, s)))

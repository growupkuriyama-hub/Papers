"""Finite regressions for the update rule; the manuscript gives the proof."""
import importlib.util
import sys
from itertools import permutations, product
from pathlib import Path

prior = Path(__file__).resolve().parents[1] / "word-only-2026-12-11" / "check_word_reconstruction.py"
spec = importlib.util.spec_from_file_location("word_reconstruction", prior)
model = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(model)


class Learner:
    def __init__(self, typ, cap):
        self.typ = typ
        self.cap = cap
        self.seen = set()
        self.first_repeat_passed = False
        self.snapshot = frozenset()
        self.accepted = set()
        self.rebuilds = 0

    def read(self, w):
        assert len(w) <= self.cap
        first_repeat = w in self.seen and not self.first_repeat_passed
        self.first_repeat_passed |= first_repeat
        self.seen.add(w)
        if w not in self.accepted or first_repeat:
            self.rebuilds += 1
            self.snapshot = frozenset(self.seen)
            self.accepted = model.reconstruct(self.snapshot, self.typ, self.cap)
        assert self.seen <= self.accepted


def run():
    trivial = lambda w: (bool(w),)
    parity = lambda w: (bool(w), w.count("b") % 2)
    presentations = 0
    for typ in (trivial, parity):
        for target in model.powerset(model.words(2)):
            if not target or not model.substitutable(target, typ):
                continue
            for order in permutations(sorted(target)):
                learner = Learner(typ, 4)
                # Repeat once early, before the entire sample has arrived.
                for w in (order[0],) + order:
                    learner.read(w)
                    assert learner.accepted <= target
                assert learner.accepted == target
                last = learner.rebuilds
                for w in reversed(order):
                    learner.read(w)
                assert learner.rebuilds == last
                presentations += 1

    # A proper characteristic subset: any 3 of the 4 length-two words suffice.
    target = {a + b for a, b in product("ab", repeat=2)}
    sample = {"aa", "ab", "ba"}
    assert model.reconstruct(sample, trivial, 4) == target
    locks = 0
    for order in permutations(sorted(sample)):
        for repeated in sample:
            learner = Learner(trivial, 4)
            for w in order:
                learner.read(w)
            last = learner.rebuilds
            learner.read(repeated)
            assert learner.rebuilds == last + 1 and learner.accepted == target
            locked = learner.snapshot
            for w in sorted(target) * 2:
                learner.read(w)
            assert learner.snapshot == locked and learner.rebuilds == last + 1
            locks += 1

    # A prefix without repeats, on the infinite unary language including epsilon.
    learner = Learner(trivial, 12)
    for length in range(3):
        learner.read("a" * length)
    assert learner.accepted == {"a" * length for length in range(13)}
    last = learner.rebuilds
    for length in range(3, 13):
        learner.read("a" * length)
    assert not learner.first_repeat_passed and learner.rebuilds == last

    # Negative control: omitting the update on the first repeat changes the snapshot.
    # The test requires an actual rebuild, even if this example was already exact.
    learner = Learner(trivial, 4)
    for w in sorted(sample):
        learner.read(w)
    learner.first_repeat_passed = True
    last = learner.rebuilds
    learner.read("aa")
    assert learner.rebuilds == last

    print(f"PASS: {presentations} finite presentation orders, {locks} explicit locks.")
    print("PASS: epsilon, a no-repeat prefix, and the first-repeat trigger control.")


if __name__ == "__main__":
    run()

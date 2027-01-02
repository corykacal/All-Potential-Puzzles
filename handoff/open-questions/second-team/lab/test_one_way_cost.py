"""Tests for one_way_cost.py. Run: python3 -m pytest test_one_way_cost.py  (or python3 test_one_way_cost.py)"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import one_way_cost as m


def test_layered_counterexample():
    # s=0 -> a=1, b=2 -> a, b -> c=3
    adj = [[1], [], [1, 3]]
    adj.append([])
    d = m.undirected_bfs((0, 0), m.plain_layer_nbrs(4, adj, 2))
    assert (3, 1) in d
    assert 3 not in m.directed_dist(4, adj)


def test_machines_exact():
    stats, _ = m.check_all(trials=120, seed=7)
    n = stats["total"]
    assert stats["history_ok"] == n
    assert stats["pruned_ok"] == n
    assert stats["saturated_ok"] == n
    assert stats["ratchet_ok"] == n
    assert stats["history_unfaithful"] == 0
    assert stats["plain_wrong_set"] > 0
    assert stats["pruned_unfaithful"] > 0


def test_spike_family_copies():
    for k, n, T, copies, ok in m.family_report(6):
        assert ok
        assert copies == k


def test_cancel():
    assert m.cancel_word([(True, (0, 1)), (False, (0, 1))]) == []
    assert m.cancel_word([(True, (0, 1)), (False, (2, 1))]) == [(True, (0, 1)), (False, (2, 1))]


if __name__ == "__main__":
    test_layered_counterexample()
    test_machines_exact()
    test_spike_family_copies()
    test_cancel()
    print("all tests passed")

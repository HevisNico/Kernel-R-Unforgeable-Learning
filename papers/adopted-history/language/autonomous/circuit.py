"""An autonomous feedback loop on a centered output layer.

All arrays have a leading batch dimension except the shared background.
No data loader, prompt, report, clock, vocabulary table or stopping rule.
"""
from typing import NamedTuple
import numpy as np


class State(NamedTuple):
    total: np.ndarray       # sum of the fast rows
    log_share: np.ndarray   # log of each row's share of that sum
    direction: np.ndarray   # one per row, or one shared direction
    active: np.ndarray      # current output weights minus background


def log_normalize(scores):
    shifted = scores - scores.max(axis=-1, keepdims=True)
    return shifted - np.log(np.exp(shifted).sum(axis=-1, keepdims=True))


def start(update):
    """Factor the surviving matrix M into shares and directions."""
    total = update.sum(axis=1)
    norm2 = (total * total).sum(axis=1, keepdims=True)
    if np.any(norm2 == 0):
        raise ValueError("A nonzero total is required")
    x = np.einsum("bvd,bd->bv", update, total) / norm2
    if np.any(x < 0) or not np.allclose(x.sum(axis=1), 1):
        raise ValueError("The projection shares must be a distribution")
    missing = (x == 0)
    if np.any(update[missing] != 0):
        raise ValueError("An inactive row must be zero")
    direction = update / np.where(missing, 1, x)[:, :, None]
    log_x = np.full_like(x, -np.inf)
    np.log(x, out=log_x, where=~missing)
    return State(total, log_x, direction, update)


def response(background, state, *, shared=False):
    """Each fast row stimulates its own output through the current head."""
    g, log_x, directions, active = state
    weights = background + active
    if shared or directions.shape[1] == 1:
        field = np.einsum("bvd,bd->bv", weights, 32*g)
        return log_normalize(2*field)
    # Normalize over output units separately for every internal excitation.
    fields = (32*directions) @ weights.swapaxes(1, 2)
    return np.diagonal(log_normalize(2*fields), axis1=1, axis2=2)


def advance(state, mismatch, *, retention=.8, gain=1/32):
    """Redistribute the fast rows and integrate their output."""
    g, log_x, _, active = state
    new_log_x = log_normalize(2*log_x + gain*mismatch)
    new_update = np.exp(new_log_x)[:, :, None] * g[:, None, :]
    # The next fast rows are parallel, so only one direction need be stored.
    return State(g, new_log_x, g[:, None, :], retention*active + new_update)


def tick(background, state, *, retention=.8, gain=1/32, shared=False):
    """Advance the same map once. Optional switches are for ablations only."""
    log_q = response(background, state, shared=shared)
    mismatch = np.exp(state.log_share - log_q)
    return advance(state, mismatch, retention=retention, gain=gain)

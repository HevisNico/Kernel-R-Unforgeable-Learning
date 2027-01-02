"""NumPy inference for the MIT-licensed Karpathy stories260K checkpoint.

The original trained weights and 512-token tokenizer are data only. See
https://huggingface.co/karpathy/tinyllamas/tree/main/stories260K .
This independent reader implements the llama2.c legacy binary layout for
this checkpoint only. It accepts a rectangular batch without padding.
"""
from hashlib import sha256
from pathlib import Path
import struct
import numpy as np


DIGEST = {
    "stories260K.bin": "b0a507e7ad0f626624f17112325e66691f9076d622e1d3274d103d00299f2696",
    "tok512.bin": "037cb335abb25d1fa9e8ecae30ed2a3a8ace9302862ebcdc05d51a6bbb10c312",
}


def checked(path, name):
    data = (Path(path) / name).read_bytes()
    if sha256(data).hexdigest() != DIGEST[name]:
        raise ValueError(f"Unrecognized data in {name}")
    return data


def norm(x, gain):
    return x * gain / np.sqrt(np.mean(x*x, axis=-1, keepdims=True) + 1e-5)


class Model:
    def __init__(self, path):
        data = checked(path, "tok512.bin")
        self.pieces, self.scores = [], []
        pos = 4
        for _ in range(512):
            score, length = struct.unpack_from("<fi", data, pos)
            self.pieces.append(data[pos+8:pos+8+length])
            self.scores.append(score)
            pos += 8 + length
        assert pos == len(data)
        self.index = {piece: i for i, piece in enumerate(self.pieces) if i >= 259}

        data = checked(path, "stories260K.bin")
        if struct.unpack_from("<7i", data) != (64, 172, 5, 8, 4, 512, 512):
            raise ValueError("Unexpected model layout")
        weights = np.frombuffer(data, dtype="<f4", offset=28).astype(np.float64)
        pos = 0

        def take(*shape):
            nonlocal pos
            size = int(np.prod(shape))
            pos += size
            return weights[pos-size:pos].reshape(shape)

        self.emb = take(512, 64)
        self.att = take(5, 64)
        self.wq = take(5, 64, 64)
        self.wk = take(5, 32, 64)
        self.wv = take(5, 32, 64)
        self.wo = take(5, 64, 64)
        self.ff = take(5, 64)
        self.w1 = take(5, 172, 64)
        self.w2 = take(5, 64, 172)
        self.w3 = take(5, 172, 64)
        self.final = take(64)
        # Recompute the rotary pairs in double precision.
        assert weights.size - pos == 2 * 512 * 4
        angles = np.arange(512)[:, None, None] * 10000.0 ** (-np.arange(4)/4)
        self.cos = np.cos(angles)
        self.sin = np.sin(angles)

    def encode(self, text):
        """Add BOS and the implicit initial space. Omit EOS."""
        ids = []
        for char in (" " + text if text else ""):
            bs = char.encode("utf-8")
            if bs in self.index:
                ids.append(self.index[bs])
            else:
                ids.extend(3 + b for b in bs)
        while True:
            candidates = []
            for j, (a, b) in enumerate(zip(ids, ids[1:])):
                merge = self.index.get(self.pieces[a] + self.pieces[b])
                if merge is not None:
                    candidates.append((self.scores[merge], -j, merge))
            if not candidates:
                return [1] + ids
            _, neg_j, token = max(candidates)
            ids[-neg_j:2-neg_j] = [token]

    def decode(self, ids):
        """Concatenate pieces, removing the dummy space only after BOS."""
        ids = list(ids)
        data = b"".join(bytes([i-3]) if 3 <= i < 259 else self.pieces[i]
                        for i in ids if i not in (1, 2))
        if ids and ids[0] == 1:
            data = data.removeprefix(b" ")
        return data.decode("utf-8", errors="replace")

    def forward(self, token_array):
        """Return full next-token logits and the last normalized state."""
        ids = np.asarray(token_array)
        batch, n = ids.shape
        if not (1 <= n <= 512) or np.any((ids < 0) | (ids >= 512)):
            raise ValueError("Expected 1 to 512 tokens, each in [0,511]")
        x = self.emb[ids]
        mask = np.triu(np.full((n, n), -np.inf), k=1)
        cos, sin = self.cos[:n], self.sin[:n]

        def rotate(y):
            z = y.reshape(batch, n, -1, 8)
            u, v = z[..., ::2], z[..., 1::2]
            out = np.empty_like(z)
            out[..., ::2] = cos*u - sin*v
            out[..., 1::2] = cos*v + sin*u
            return out.swapaxes(1, 2)

        for l in range(5):
            h = norm(x, self.att[l])
            q = rotate(h @ self.wq[l].T)
            k = rotate(h @ self.wk[l].T).repeat(2, axis=1)
            v = (h @ self.wv[l].T).reshape(batch, n, 4, 8)
            v = v.swapaxes(1, 2).repeat(2, axis=1)
            s = (q @ k.swapaxes(-1, -2))/np.sqrt(8) + mask
            p = np.exp(s - s.max(axis=-1, keepdims=True))
            p /= p.sum(axis=-1, keepdims=True)
            out = (p @ v).swapaxes(1, 2).reshape(batch, n, 64)
            x = x + out @ self.wo[l].T
            h = norm(x, self.ff[l])
            g = h @ self.w1[l].T
            x = x + ((g / (1 + np.exp(-g))) * (h @ self.w3[l].T)) @ self.w2[l].T
        last = norm(x[:, -1], self.final)
        return last @ self.emb.T, last

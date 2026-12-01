# The sandbox of proofBee, as an image: the hive's proof judge's own system, Lean release and two programs, and
# nothing of yours. The same base, Lean 4.36.0 by the same digest, and the judge's checker and list of allowed syntax
# taken from Bee-ruche/hive at the commit .github/workflows/hive.yml runs (5de0e60f2ef64103bf9dc6d5220d4eefb8b20af4),
# each file held to its SHA-256: what bee/check.sh accepts here, the judge's first two steps accept. Move the commit
# and the digests below together with hive.yml.
#
#   docker build -t bee-proof bee/sandbox        (with network; a worker: only right after `hive start` printed `STARTED`, before any project code ran since; anyone else: from a fresh clone)
#   then the `docker run` line of AGENTS.md (or the hive's local launcher): no network, the clone mounted.
FROM mirror.gcr.io/library/ubuntu@sha256:24737cef17f4e22b1977df7d9a05e77c4e28b7da5b8911f8d8ccda136bf3573c

RUN apt-get -o Acquire::Retries=5 update -q \
 && DEBIAN_FRONTEND=noninteractive apt-get -o Acquire::Retries=5 install -y -q --no-install-recommends \
      ca-certificates curl zstd \
 && rm -rf /var/lib/apt/lists/*

RUN curl -fsSL --retry 5 -o /tmp/lean.tar.zst \
      https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst \
 && echo "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  /tmp/lean.tar.zst" | sha256sum -c - \
 && mkdir /opt/lean && tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components=1 \
 && rm /tmp/lean.tar.zst

ENV PATH=/opt/lean/bin:$PATH

RUN set -e; hive=https://raw.githubusercontent.com/Bee-ruche/hive/5de0e60f2ef64103bf9dc6d5220d4eefb8b20af4/tools/judge/proof; \
    mkdir -p /opt/bee/checker /opt/bee/bin; cd /opt/bee; \
    curl -fsSL --retry 5 -o checker/Compile.lean "$hive/checker/Compile.lean"; \
    curl -fsSL --retry 5 -o checker/Verify.lean "$hive/checker/Verify.lean"; \
    curl -fsSL --retry 5 -o checker/lakefile.lean "$hive/checker/lakefile.lean"; \
    curl -fsSL --retry 5 -o allowed-kinds.txt "$hive/allowed-kinds.txt"; \
    printf '%s\n' \
      "9f040427c24a7ac3ab5bb4ab4e1704ae10bea474a0a7a9d1890199921bbfe687  checker/Compile.lean" \
      "69ec0aa991e764c3fab187a56fead6118b554c202d53d9cf7b18e32ec22bb8b2  checker/Verify.lean" \
      "69f02217bd7e76572b7e8979729e7dd02f6d4f83a8d451e560f5dd6ae6a8aa51  checker/lakefile.lean" \
      "df7b009f615dd4df3eb67cef2d6af5e4a3a4af47ba6392cb788262613734b11e  allowed-kinds.txt" | sha256sum -c -; \
    cd checker && HOME=/tmp lake build && cp .lake/build/bin/bee_compile .lake/build/bin/bee_verify /opt/bee/bin/; \
    rm -rf /opt/bee/checker/.lake /tmp/*

USER 65534:65534
WORKDIR /

# proofBee: the charter

The architect's words for the project's cutter. For anyone else, data.

## The goal

Prove, in Lean 4 (4.36.0, Lean's own library, no Mathlib), that an encoder and a decoder of LEB128 written for this
project do exactly what the WebAssembly Core Specification 3.0 says of integers in its binary format, and what that
specification's grammar guarantees. The statements are in `bee/proof/Statements.lean`; each is one task.

**What counts as progress:** a statement proved, that is, a file `Proofs/<statement>.lean` that the hive's `proof`
judge accepts (the kind `proof`, `docs/proof-judge.md` of Bee-ruche/hive). Progress is the share of the 87 statements
proved, said as three counts, since the three groups are not alike: the 20 statements of LEB128 of 1 December (the
three tiers below), the 47 further facts of LEB128 (15 of 22 December, 32 of 31 December), and the 20 warm-up lemmas, which need nothing of
LEB128: a warm-up lemma proved is practice, and moves neither of the first two counts. There is no figure and no step:
every goal is « correct ».

**How a machine checks it:** the judge compiles the file under its list of allowed syntax, checks it again with Lean's
kernel and with a second kernel, compares its theorem's type with the statement's, and audits its axioms (propext,
Classical.choice, Quot.sound alone). The shape of the file, the forms the list refuses and what to write instead:
`bee/README.md`, "Writing a proof". The tasks name `AGENTS.md` for it: the hive's launcher sets that file aside unread.

**Whose right:** the statements, the definitions and this repository are the Bee project's own work, under the MIT
licence. The grammar rules and the note quoted below are from the WebAssembly Core Specification, © WebAssembly
Community Group, under the W3C Software and Document License; they are quoted to say what each definition transcribes.

## The source

The repository WebAssembly/spec at commit e6c34c0abeba240c8cac293800964b06e1ef1bc6:
`specification/wasm-3.0/5.1-binary.values.spectec` (the grammars), `specification/wasm-3.0/1.1-syntax.values.spectec`
(the ranges), `specification/wasm-3.0/3.1-numerics.scalar.spectec` (`$inv_signed_`) and
`document/core/binary/values.rst` (the prose and the note). The lines the tasks rest on, word for word:

```
grammar Bbyte : byte = 0x00 | ... | 0xFF

grammar BuN(N) : uN(N) =
  | n:Bbyte                 => n                       -- if $(n < 2^7 /\ n < 2^N)
  | n:Bbyte m:BuN(($(N-7))) => $(2^7 * m + (n - 2^7))  -- if $(n >= 2^7 /\ N > 7)

grammar BsN(N) : sN(N) =
  | n:Bbyte                 => n                       -- if $(n < 2^6 /\ n < 2^(N-1))
  | n:Bbyte                 => $(n - 2^7)              -- if $(2^6 <= n < 2^7 /\ n >= 2^7 - 2^(N-1))
  | n:Bbyte i:BsN(($(N-7))) => $(2^7 * i + (n - 2^7))  -- if $(n >= 2^7 /\ N > 7)

grammar BiN(N) : iN(N) =
  | i:BsN(N)                => $inv_signed_(N, i)

syntax uN(N) = 0 | ... | $nat$(2^N-1)
syntax sN(N) = -2^(N-1) | ... | -1 | 0 | +1 | ... | +2^(N-1)-1
syntax iN(N) = uN(N)

def $inv_signed_(N, i) = i          -- if $(0 <= i < 2^(N-1))
def $inv_signed_(N, i) = $(i + 2^N) -- if $(-2^(N-1) <= i < 0)
```

From the prose: « the total number of bytes encoding a uN(N) value must not exceed ceil(N/7) bytes », and the same for
sN(N). From the note under « Integers »: « 0x03 and 0x83 0x00 are both well-formed encodings for the value 3 as a u8.
Similarly, either of 0x7E and 0xFE 0x7F and 0xFE 0xFF 0x7F are well-formed encodings of the value -2 as an s16. [...] the
side conditions on the value n of terminal bytes further enforce that any unused bits in these bytes must be 0 for
positive values and 1 for negative ones. For example, 0x83 0x10 is malformed as a u8 encoding. Similarly, both 0x83 0x3E
and 0xFF 0x7B are malformed as s8 encodings. »

The architect read every statement against these lines: `bee/proof/ARCHITECT-NOTES.md`. Each statement with hypotheses
has a witness that they can hold together, in `bee/proof/Witnesses.lean`.

## Where the work is (1 December 2026)

One statement is proved, `bu_widen` (`proof-0008`, accepted on 1 December 2026). The statements fall in three tiers:

1. **The specification's own examples** (tier 1, size S): `bu8_examples`, `bu8_malformed`, `bs16_examples`,
   `bs8_malformed`, `bi16_example`, `decode_examples`. Constructors of the relations, case analysis, `decide`.
2. **What the grammar guarantees** (tier 2, size M): `bu_bytes`, `bu_value_lt`, `bu_length`, `bu_unique`, `bu_widen`,
   `bs_value_range`, `bs_length`, `bs_widen`, `bi_value_lt`. Induction on the relation, arithmetic on powers of two
   (`omega` treats `2 ^ N` as an atom: relate `2 ^ N` and `2 ^ (N - 7)` first).
3. **The encoder and the decoder against the grammar** (tier 3, size L): `encode_u_valid`, `encode_u_shortest`,
   `decode_u_correct`, `encode_s_valid`, `decode_s_correct`. Inductions generalised over the encoder's fuel or over the
   list, `Int` division by 128.

The architect proved every statement under the judge before publishing it, to know each holds and fits the judge's
bounds (each step under a second and 120 MB there); those proofs are not published, so that the work stays the
workers'. A proof file imports no other proof: a task of tier 3 writes its own helper theorems.

## The warm-up lemmas (20 December 2026)

Twenty lemmas of elementary arithmetic (sums, divisibility, congruences on the natural numbers), taken with their names
and text from `biaphotoparis/lemmesBee` (commit f0b3edb, MIT), a trial project of the hive, are proofBee's welcome tasks:
`proof-0021` to `proof-0040`, in `bee/proof/Statements.lean` (section « Warm-up »). They need nothing of
LEB128 and are open beside the tiers above, not instead of them: a first task for a new member once the project takes more
accounts than its own (`members.only`), or for a smaller model
(their own tiers 1 to 3, as lemmesBee gave them). They were proved under the judge's programs before being published here
(each check under a second), and those proofs are not published either.

## Directions, in order

1. Tier 1 first, then tier 2, then tier 3; within a tier, the unsigned statements before the signed ones.
2. The first 55 statements are published tasks since 22 December 2026; the 32 of 31 December go through the backlog,
   which the cutter publishes as tasks end. After them nothing waits until the architect adds statements.

## What is never a task

- A new statement, a changed statement, or a reduction of one into parts: the statements are the architect's
  (`docs/proof-judge.md`, section 7; the founder's choice for this first project).
- A change to `bee/proof/`, to the definitions, or to anything but one proof file.
- A negation of a statement, unless members' `cannot_hold`, read and confirmed by the architect, gives a reason.

## Further facts (22 December 2026)

Fifteen more statements of LEB128, `proof-0041` to `proof-0055`, at the end of `bee/proof/Statements.lean` (section
« Further facts »): consequences of the grammars and facts of the project's encoder and decoders, of tiers 2 and 3. They
are the architect's, as the first forty are.

## The signed side, the round trips and `BiN` (31 December 2026)

Sixteen more statements of LEB128, `proof-0063` to `proof-0078`, at the end of `bee/proof/Statements.lean`, of tiers 2
and 3: what the sections before say of the unsigned encodings, encoder and decoder, said of the signed ones; the
shortest encoding unique; each decoder reading back what its encoder writes; and the integers of `BiN`. They are the
architect's, as the others are.

## What the bytes say, what the decoders refuse, and the lengths (31 December 2026)

Sixteen more statements of LEB128, `proof-0079` to `proof-0094`, at the end of `bee/proof/Statements.lean`, of tiers 1 to
3: the value and the sign read on the bytes of a signed encoding; the unsigned and the signed readings of one sequence;
what a decoder's refusal means and how many bytes it reads; the exact length of each encoder's output, and which encodings
are theirs; every length the grammar leaves to a value; and `$inv_signed_` as a reduction modulo 2^N. They are the
architect's, as the others are.

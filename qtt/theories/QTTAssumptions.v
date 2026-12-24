(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetTheory.
From MetaRocq.QTT Require Import QTTMult QTTSyntax QTTTyping QTTErasure QTTConsistency.

(** * Instantiations of Phase 1.5 QTT Consistency Theorems

    Instantiate [QTTConsistency], [QTTConsistencyAxioms], [QTTConsistencyEM],
    and [QTTConsistencyAC] at arbitrary models of [IZFU], [IZFU_EM], and
    [IZFU_AC], matching [setmodel/theories/Assumptions.v]. *)

Declare Module Z : SetTheory.IZFU.

(** Axiom-free Phase 1.5 QTT consistency in every model of [IZFU]. *)
Module QC := QTTConsistency.QTTConsistency Z.

(** Phase 1.5 QTT consistency with [safe_axioms] (FunExt, PropExt, UIP,
    ProofIrrel, Streicher K, Quot.sound, SProp Eq). *)
Module QCX := QTTConsistency.QTTConsistencyAxioms Z.

(** With Excluded Middle in every model of [IZFU_EM]. *)
Declare Module ZE : SetTheory.IZFU_EM.
Module QCE := QTTConsistency.QTTConsistencyEM ZE.

(** With Excluded Middle + Choice in every model of [IZFU_AC]. *)
Declare Module ZA : SetTheory.IZFU_AC.
Module QCA := QTTConsistency.QTTConsistencyAC ZA.

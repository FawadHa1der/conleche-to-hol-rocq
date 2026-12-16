(** The two partitions come from different concrete runs. This file
    isolates their agreement at the workspace reads. No hypothesis
    mentions the return value of check_block. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaCheckerSourceProgram
  AguaLPendingInstallFrame AguaLPendingIndBranch AguaLPendingIndWidth AguaLPendingBlockSites.
Import ListNotations X64Words X64CompilerBin AguaL AguaLPendingInstallFrame
  AguaLPendingIndBranch AguaLPendingIndWidth AguaLPendingBlockSites.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockFinal.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add mul ld64.

Definition Agree (forms : word) (ctors : Z) (nf nc nr nrT majorT majorR : word) :=
  forms = nf /\ ctors = U nc /\ nrT = nr /\ majorR = majorT.

Definition Layout k v src n shape site :=
  forall forms ctors nf nc nr nrT majorT majorR,
    Sites k v src n shape site forms ctors nf nc nr nrT majorT majorR ->
    Agree forms ctors nf nc nr nrT majorT majorR.

Theorem count k v src n shape site replies final :
  Layout k v src n shape site ->
  run AguaCheckerSourceProgram k "check_block" [v;src;n;shape] site = Ok (replies,final) ->
  U (hd (W 0) replies) = U v + U n.
Proof.
  intros Frame Run. destruct (sites _ _ _ _ _ _ _ _ Run) as
    (forms & ctors & nf & nc & nr & nrT & majorT & majorR & Points & Width & Enough & Result).
  destruct (Frame _ _ _ _ _ _ _ _ Points) as (Types & Groups & Recursors & Majors).
  rewrite Result, Types, Groups, Majors, Z.min_l by exact Enough.
  rewrite Recursors. lia.
Qed.

Definition Workspace base i (infos : list ConstantInfo) params v :=
  forall k before blocks packed p shape site,
    Live base before ->
    run AguaCheckerSourceProgram (Datatypes.S k) "ind_block_to_erec"
      [W (Z.of_nat i)] before = Ok (blocks,packed) ->
    Live base packed ->
    U (hd (W 0) (tl blocks)) = Z.of_nat (List.length infos) ->
    ld64 packed (tier0 67) (add (W 5) (mul (W 8) (W (Z.of_nat i)))) = Ok p ->
    U p = Z.of_nat params ->
    Reached k (hd (W 0) blocks) (hd (W 0) (tl blocks)) p packed shape site ->
    Layout k v (hd (W 0) blocks) (hd (W 0) (tl blocks)) shape site.

Theorem general base i infos params v :
  Workspace base i infos params v -> General base i infos params v.
Proof.
  intros Frame k before blocks packed p shape site replies final
    First Copy Kept Size Load Param Path Run.
  exact (count _ _ _ _ _ _ _ _
    (Frame k before blocks packed p shape site First Copy Kept Size Load Param Path) Run).
Qed.

Theorem disagreement k v src n shape site replies final :
  run AguaCheckerSourceProgram k "check_block" [v;src;n;shape] site = Ok (replies,final) ->
  U (hd (W 0) replies) <> U v + U n ->
  exists forms ctors nf nc nr nrT majorT majorR,
    Sites k v src n shape site forms ctors nf nc nr nrT majorT majorR /\
    U nf + U nc + U nr = U n /\ U nrT <= U majorT /\
    (forms <> nf \/ ctors <> U nc \/ nrT <> nr \/ majorR <> majorT).
Proof.
  intros Run Wrong. destruct (sites _ _ _ _ _ _ _ _ Run) as
    (forms & ctors & nf & nc & nr & nrT & majorT & majorR & Points & Width & Enough & Result).
  exists forms, ctors, nf, nc, nr, nrT, majorT, majorR.
  split; [exact Points|]. split; [exact Width|]. split; [exact Enough|].
  destruct (X64Words.eqb forms nf) eqn:Types; [|left; apply X64Words.eqb_false; exact Types].
  apply X64Words.eqb_spec in Types. subst forms. right.
  destruct (Z.eq_dec ctors (U nc)) as [Equal|Different]; [|left; exact Different].
  subst ctors. right.
  destruct (X64Words.eqb nrT nr) eqn:Rec; [|left; apply X64Words.eqb_false; exact Rec].
  apply X64Words.eqb_spec in Rec. subst nrT. right.
  intro Equal. subst majorR. rewrite Z.min_l in Result by exact Enough. lia.
Qed.

End AguaLPendingBlockFinal.
Print Assumptions AguaLPendingBlockFinal.count AguaLPendingBlockFinal.general
  AguaLPendingBlockFinal.disagreement.

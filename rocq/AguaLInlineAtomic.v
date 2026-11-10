(** Caller-frame simulation for every atomic source statement, including
    array copies/scans, returns, aborts and explicit bounds errors. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLDefAssignAgreement AguaLInlineBounds AguaLInlineLowerState AguaLInlineCallerPost.
Import ListNotations X64Words AguaL AguaLDefAssignAgreement AguaLInlineBounds AguaLInlineLowerState AguaLInlineCallerPost.
Set Implicit Arguments.
Module AguaLInlineAtomic.
Definition atomicStatement c := match c with Seq _ _|Ite _ _ _|While _ _|Call _ _ _=>false|_=>true end.
Ltac below_eval e Rel := match type of Rel with Below ?o ?s ?t=>rewrite (@expr_below_correct e o s t ltac:(lia) Rel) end.
Ltac below_warr e Rel := match type of Rel with Below ?o ?s ?t=>rewrite (@warr_below_correct e o s t ltac:(lia) Rel) end.
Ltac below_memory Rel := rewrite (proj1 Rel).
Ltac below_finish Rel := first [reflexivity|split; [reflexivity|first [exact Rel|apply below_set; exact Rel|apply below_heap; exact Rel]]].
Theorem atomic_step_below c p q k l o s t : atomicStatement c=true -> stmtBound c<=o -> Below o s t ->
  CallerRelated o (step p k c s) (step q l c t).
Proof.
  destruct c as [|x e|a i e|a i e|a b|condition a b|condition a| |es|xs f args|e|g e|
    a u i e|d di a si n|d di a si n|x a i e classes|a u i e];
    intros Atomic Bound Rel; cbn [atomicStatement] in Atomic; try discriminate; cbn [stmtBound] in Bound; cbn [step].
  - below_finish Rel.
  - below_eval e Rel; destruct (evalE e s); cbn [bind]; below_finish Rel.
  - below_eval i Rel; below_eval e Rel; below_memory Rel; destruct (evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (bound w (bytes (heap s) a)); below_finish Rel.
  - below_eval i Rel; below_eval e Rel; below_memory Rel; destruct (evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (bound w (words (heap s) (tier0 a))); below_finish Rel.
  - below_finish Rel.
  - rewrite (@args_below_correct es o s t Bound Rel); destruct (evalArgs es s); cbn [bind]; below_finish Rel.
  - below_eval e Rel; destruct (evalE e s); reflexivity.
  - below_eval e Rel; below_memory Rel; destruct (evalE e s); cbn [bind]; below_finish Rel.
  - below_eval u Rel; below_eval i Rel; below_eval e Rel; below_memory Rel;
      destruct (evalE u s),(evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (bound w0 (words (heap s) (tierA a w))); below_finish Rel.
  - below_warr d Rel; below_eval di Rel; below_warr a Rel; below_eval si Rel; below_eval n Rel; below_memory Rel.
    destruct (evalWarr d s),(evalE di s),(evalWarr a s),(evalE si s),(evalE n s); cbn [bind]; try reflexivity.
    destruct (blockBound w w1 (words (heap s) t0) && blockBound w0 w1 (words (heap s) t1)); below_finish Rel.
  - below_warr d Rel; below_eval di Rel; below_eval si Rel; below_eval n Rel; below_memory Rel.
    destruct (evalWarr d s),(evalE di s),(evalE si s),(evalE n s); cbn [bind]; try reflexivity.
    destruct (blockBound w w1 (words (heap s) t0) && blockBound w0 w1 (src8 (heap s) a)); below_finish Rel.
  - below_eval i Rel; below_eval e Rel; below_memory Rel; destruct (evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct ((U w<=?U w0)%Z && (U w0<=?Z.of_nat (List.length (src8 (heap s) a)))%Z); below_finish Rel.
  - below_eval u Rel; below_eval i Rel; below_eval e Rel; below_memory Rel;
      destruct (evalE u s),(evalE i s),(evalE e s); cbn [bind]; try reflexivity.
    destruct (U w0 / 2 <? Z.of_nat (List.length (words (heap s) (tierA a w))))%Z; below_finish Rel.
Qed.
Print Assumptions atomic_step_below.
End AguaLInlineAtomic.

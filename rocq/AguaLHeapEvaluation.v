(** Exact evaluation, including failures, is insensitive to arrays outside
    the domains selected by the actual compiler WF check. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLTable AguaLTableFacts AguaLCompilerWF AguaLHeapRestriction.
Import ListNotations AguaLTable AguaLTableFacts AguaLCompilerWF AguaLHeapRestriction.
Set Implicit Arguments.
Module AguaLHeapEvaluation.
Lemma heap_source_eq t m n src : HeapEq t m n -> byteSourceWF t src=true -> AguaL.src8 m src=AguaL.src8 n src.
Proof. intros Eq WF; destruct src; [apply (heap_eq_bytes Eq),WF|reflexivity]. Qed.
Lemma selected32_domain t id tier s value : tier32Ok t id tier=true -> AguaL.evalE tier s=AguaL.Ok value ->
  dom64 t (AguaL.tierA id value)=true.
Proof.
  destruct tier; cbn [tier32Ok]; intros Dom Eval; try (apply table_tier_domain,Dom).
  cbn [AguaL.evalE] in Eval; inversion Eval; subst value; exact Dom.
Qed.
Theorem heap_expr_eq t nl e s u : StateEq t s u -> exprWF nl t e=true -> AguaL.evalE e s=AguaL.evalE e u.
Proof.
  intros [Heap Locals]; induction e as [v|x|op e1 IH1 e2 IH2|id i IHi|id i IHi|id|id|
    op e1 IH1 e2 IH2|bs i IHi|g|id tier IHt i IHi|id tier IHt|src i IHi|id tier IHt i IHi|id tier IHt i IHi high];
    intro WF; cbn [exprWF] in WF; repeat rewrite andb_true_iff in WF; cbn [AguaL.evalE].
  - reflexivity.
  - now rewrite Locals.
  - destruct WF as [A B]; rewrite (IH1 A),(IH2 B); reflexivity.
  - destruct WF as [Dom Index]; rewrite (IHi Index); unfold AguaL.ld8; rewrite (heap_eq_bytes Heap id Dom); reflexivity.
  - destruct WF as [Dom Index]; rewrite (IHi Index); unfold AguaL.ld64; rewrite (heap_eq_words Heap (AguaL.tier0 id) Dom); reflexivity.
  - unfold AguaL.len8; rewrite (heap_eq_bytes Heap id WF); reflexivity.
  - unfold AguaL.len64; rewrite (heap_eq_words Heap (AguaL.tier0 id) WF); reflexivity.
  - destruct WF as [A B]; rewrite (IH1 A),(IH2 B); reflexivity.
  - destruct WF as [_ Index]; rewrite (IHi Index); reflexivity.
  - rewrite (heap_eq_globals Heap); reflexivity.
  - destruct WF as [[Dom Tier] Index]; rewrite (IHt Tier),(IHi Index).
    destruct (AguaL.evalE tier u); cbn [AguaL.bind]; [|reflexivity].
    unfold AguaL.ld64; rewrite (heap_eq_words Heap (AguaL.tierA id w)) by (apply table_tier_domain,Dom); reflexivity.
  - destruct WF as [Dom Tier]; rewrite (IHt Tier).
    destruct (AguaL.evalE tier u); cbn [AguaL.bind]; [|reflexivity].
    unfold AguaL.len64; rewrite (heap_eq_words Heap (AguaL.tierA id w)) by (apply table_tier_domain,Dom); reflexivity.
  - destruct WF as [Source Index]; rewrite (IHi Index); unfold AguaL.ld8x8;
      rewrite (@heap_source_eq t (AguaL.heap s) (AguaL.heap u) src Heap Source); reflexivity.
  - destruct WF as [[Dom Tier] Index]; rewrite (IHt Tier),(IHi Index).
    destruct (AguaL.evalE tier u) as [v|err] eqn:Value; cbn [AguaL.bind]; [|reflexivity].
    unfold AguaL.ld32; rewrite (heap_eq_words Heap (AguaL.tierA id v)) by (eapply selected32_domain; eauto); reflexivity.
  - destruct WF as [[Dom Tier] Index]; rewrite (IHt Tier),(IHi Index).
    destruct (AguaL.evalE tier u); cbn [AguaL.bind]; [|reflexivity].
    unfold AguaL.ld64; rewrite (heap_eq_words Heap (AguaL.tierA id w)) by (apply table_tier_domain,Dom); reflexivity.
Qed.
Theorem heap_cond_eq t nl c s u : StateEq t s u -> condWF nl t c=true -> AguaL.evalC c s=AguaL.evalC c u.
Proof.
  intro Eq; induction c; cbn [condWF AguaL.evalC]; intro WF; repeat rewrite andb_true_iff in WF.
  - destruct WF as [A B]; rewrite (@heap_expr_eq t nl e s u Eq A),(@heap_expr_eq t nl e0 s u Eq B); reflexivity.
  - destruct WF as [A B]; rewrite (IHc1 A),(IHc2 B); reflexivity.
  - destruct WF as [A B]; rewrite (IHc1 A),(IHc2 B); reflexivity.
  - rewrite (IHc WF); reflexivity.
Qed.
Theorem heap_args_eq t nl es s u : StateEq t s u -> forallb (exprWF nl t) es=true -> AguaL.evalArgs es s=AguaL.evalArgs es u.
Proof.
  intro Eq; induction es as [|e es IH]; cbn [forallb AguaL.evalArgs]; [reflexivity|].
  rewrite andb_true_iff; intros [E Es]; rewrite (@heap_expr_eq t nl e s u Eq E),(IH Es); reflexivity.
Qed.
Print Assumptions heap_expr_eq.
End AguaLHeapEvaluation.

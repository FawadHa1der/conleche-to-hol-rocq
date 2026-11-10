(** Every non-control source statement preserves the declared-array heap
    relation, including exact errors, tier writes, copies and scanning. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import AguaL AguaLTable AguaLTableFacts AguaLCompilerWF AguaLHeapRestriction
  AguaLHeapEvaluation AguaLHeapUpdates AguaLHeapSources.
Import ListNotations AguaLTable AguaLTableFacts AguaLCompilerWF AguaLHeapRestriction AguaLHeapEvaluation AguaLHeapUpdates AguaLHeapSources.
Set Implicit Arguments.
Module AguaLHeapAtomic.
Definition atomicHeapStmt c := match c with AguaL.Seq _ _|AguaL.Ite _ _ _|AguaL.While _ _|AguaL.Call _ _ _=>false|_=>true end.
Theorem heap_atomic_eq t p nl c k s u : atomicHeapStmt c=true -> stmtWF p nl t c=true -> StateEq t s u ->
  ResultEq t (AguaL.step p k c s) (AguaL.step p k c u).
Proof.
  intros Atomic WF Eq; destruct Eq as [Heap Locals]; assert (Eq:StateEq t s u) by (split; assumption).
  destruct c as [|x e|id i e|id i e|a b|cond a b|cond a| |es|xs name args|e|g e|id tier i e|
    dst di src si count|dst di src si count|x src i last classes|id tier i e];
    try discriminate; cbn [stmtWF] in WF; try unfold operandWF in WF; repeat rewrite andb_true_iff in WF; cbn [AguaL.step].
  - apply result_eq_ok,Eq.
  - destruct WF as [_ E]; rewrite (@heap_expr_eq t nl e s u Eq E).
    destruct (AguaL.evalE e u); cbn [AguaL.bind]; [apply result_eq_ok,state_set_loc,Eq|reflexivity].
  - destruct WF as [[Dom I] E]; rewrite (@heap_expr_eq t nl i s u Eq I),(@heap_expr_eq t nl e s u Eq E).
    destruct (AguaL.evalE i u), (AguaL.evalE e u); cbn [AguaL.bind]; try reflexivity.
    rewrite (heap_eq_bytes Heap id Dom); destruct (AguaL.bound w (AguaL.bytes (AguaL.heap u) id)); [|reflexivity].
    apply result_eq_ok,state_set_heap; [exact Eq|apply heap_set8; assumption].
  - destruct WF as [[Dom I] E]; rewrite (@heap_expr_eq t nl i s u Eq I),(@heap_expr_eq t nl e s u Eq E).
    destruct (AguaL.evalE i u), (AguaL.evalE e u); cbn [AguaL.bind]; try reflexivity.
    rewrite (heap_eq_words Heap (AguaL.tier0 id) Dom); destruct (AguaL.bound w (AguaL.words (AguaL.heap u) (AguaL.tier0 id))); [|reflexivity].
    apply result_eq_ok,state_set_heap; [exact Eq|apply heap_set64; assumption].
  - apply result_eq_ok,Eq.
  - destruct WF as [Args _]; rewrite (@heap_args_eq t nl es s u Eq Args).
    destruct (AguaL.evalArgs es u); cbn [AguaL.bind]; [apply result_eq_ok,Eq|reflexivity].
  - rewrite (@heap_expr_eq t nl e s u Eq WF); destruct (AguaL.evalE e u); reflexivity.
  - destruct WF as [_ E]; rewrite (@heap_expr_eq t nl e s u Eq E).
    destruct (AguaL.evalE e u); cbn [AguaL.bind]; [|reflexivity].
    apply result_eq_ok,state_set_heap; [exact Eq|apply heap_global,Heap].
  - destruct WF as [[[[Dom _] Tier] I] E].
    rewrite (@heap_expr_eq t nl tier s u Eq Tier),(@heap_expr_eq t nl i s u Eq I),(@heap_expr_eq t nl e s u Eq E).
    destruct (AguaL.evalE tier u) as [v|err],(AguaL.evalE i u) as [j|err'],(AguaL.evalE e u) as [w|err'']; cbn [AguaL.bind]; try reflexivity.
    assert (Selected:dom64 t (AguaL.tierA id v)=true) by (apply table_tier_domain,Dom).
    rewrite (heap_eq_words Heap (AguaL.tierA id v) Selected); destruct (AguaL.bound j (AguaL.words (AguaL.heap u) (AguaL.tierA id v))); [|reflexivity].
    apply result_eq_ok,state_set_heap; [exact Eq|apply heap_set64; assumption].
  - destruct WF as [[[[Dst [_ DI]] Src] [_ SI]] [_ Count]].
    rewrite (@heap_warr_eq t nl dst s u Eq Dst),(@heap_warr_eq t nl src s u Eq Src),
      (@heap_expr_eq t nl di s u Eq DI),(@heap_expr_eq t nl si s u Eq SI),(@heap_expr_eq t nl count s u Eq Count).
    destruct (AguaL.evalWarr dst u) as [da|err] eqn:DA,(AguaL.evalWarr src u) as [sa|err'] eqn:SA,
      (AguaL.evalE di u) as [i|err''],(AguaL.evalE si u) as [j|err'''],(AguaL.evalE count u) as [n|err'''']; cbn [AguaL.bind]; try reflexivity.
    pose proof (@heap_warr_domain t nl dst u da Dst DA) as DDom; pose proof (@heap_warr_domain t nl src u sa Src SA) as SDom.
    rewrite (heap_eq_words Heap da DDom),(heap_eq_words Heap sa SDom).
    destruct (AguaL.blockBound i n (AguaL.words (AguaL.heap u) da) && AguaL.blockBound j n (AguaL.words (AguaL.heap u) sa)); [|reflexivity].
    apply result_eq_ok,state_set_heap; [exact Eq|apply heap_copy64; assumption].
  - destruct WF as [[[[Dst [_ DI]] Source] [_ SI]] [_ Count]].
    rewrite (@heap_warr_eq t nl dst s u Eq Dst),(@heap_expr_eq t nl di s u Eq DI),
      (@heap_expr_eq t nl si s u Eq SI),(@heap_expr_eq t nl count s u Eq Count).
    destruct (AguaL.evalWarr dst u) as [da|err] eqn:DA,(AguaL.evalE di u) as [i|err'],
      (AguaL.evalE si u) as [j|err''],(AguaL.evalE count u) as [n|err''']; cbn [AguaL.bind]; try reflexivity.
    pose proof (@heap_warr_domain t nl dst u da Dst DA) as DDom.
    rewrite (heap_eq_words Heap da DDom),(@heap_source_eq t (AguaL.heap s) (AguaL.heap u) src Heap Source).
    destruct (AguaL.blockBound i n (AguaL.words (AguaL.heap u) da) && AguaL.blockBound j n (AguaL.src8 (AguaL.heap u) src)); [|reflexivity].
    apply result_eq_ok,state_set_heap; [exact Eq|apply heap_copy8w; assumption].
  - destruct WF as [[[[[_ Source] [_ I]] [_ Last]] _] _].
    rewrite (@heap_expr_eq t nl i s u Eq I),(@heap_expr_eq t nl last s u Eq Last).
    destruct (AguaL.evalE i u) as [v|err],(AguaL.evalE last u) as [w|err']; cbn [AguaL.bind]; try reflexivity.
    rewrite (@heap_source_eq t (AguaL.heap s) (AguaL.heap u) src Heap Source).
    destruct (_ && _); [apply result_eq_ok,state_set_loc,Eq|reflexivity].
  - destruct WF as [[[[Dom _] Tier] I] E].
    rewrite (@heap_expr_eq t nl tier s u Eq Tier),(@heap_expr_eq t nl i s u Eq I),(@heap_expr_eq t nl e s u Eq E).
    destruct (AguaL.evalE tier u) as [v|err] eqn:Value,(AguaL.evalE i u) as [j|err'],(AguaL.evalE e u) as [w|err'']; cbn [AguaL.bind]; try reflexivity.
    assert (Selected:dom64 t (AguaL.tierA id v)=true) by (eapply selected32_domain; eauto).
    rewrite (heap_eq_words Heap (AguaL.tierA id v) Selected); destruct (_ <? _)%Z; [|reflexivity].
    apply result_eq_ok,state_set_heap; [exact Eq|apply heap_set32; assumption].
Qed.
Print Assumptions heap_atomic_eq.
End AguaLHeapAtomic.

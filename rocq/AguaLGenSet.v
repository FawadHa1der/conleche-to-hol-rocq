(** Full genSet success/error refinement after genInPlace: conflict-aware
    register targets, direct immediate stack stores, and generated stack
    stores. All selectors are the actual compiler functions. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLExprFacts AguaLExprBinary AguaLScalar AguaLErrorFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors AguaLGenInto AguaLGenStoreValue
  AguaLCompileContext AguaLCompileValues AguaLCompileStores AguaLLocalTarget AguaLLocalUpdate AguaLInPlaceAlu AguaLInPlaceCorrect AguaLInPlaceErrors.
Import ListNotations X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLExprFacts AguaLExprBinary AguaLScalar AguaLErrorFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors AguaLGenInto AguaLGenStoreValue
  AguaLCompileContext AguaLCompileValues AguaLCompileStores AguaLLocalTarget AguaLLocalUpdate AguaLInPlaceAlu AguaLInPlaceCorrect AguaLInPlaceErrors.
Set Implicit Arguments.
Module AguaLGenSet.
Record SetPre c w l d x e : Prop := {
  set_pool : PoolPre c w l d e (pool c);
  set_layout : Layouts (exprContext c) e;
  set_owned : localOwned c x d;
  set_destination : match lookupAlloc x (allocation c) with
    | Some r=>IntoPre c w l d e r (pool c)
    | None=>Pre (genContext c) w l d e RAX (without RAX (pool c)) end
}.
Lemma rax_pool_subset c : forall r,allowed RAX (without RAX (pool c)) r -> In r (pool c).
Proof. intros r [Eq|R]; [subst r; now left|eapply without_member; exact R]. Qed.
Lemma localOwned_regFrame A c x d t : RegFrame A d t -> ~A RSP -> localOwned c x d -> localOwned c x t.
Proof.
  intros F SP Owned; unfold localOwned in *; destruct (lookupAlloc x (allocation c)); [exact I|].
  rewrite (rf_memory F),(addr_regFrame F); [exact Owned|split; [exact SP|exact I]].
Qed.
Theorem genSet_correct c w l x e d value code : genSet c x e=Some code -> AguaL.evalE e l=AguaL.Ok value ->
  SetPre c w l d x e ->
  Triple code (fun t=>t=d) (fun t=>LocalUpdateResult (fun r=>In r (pool c)) (fun _=>False) c x d value t).
Proof.
  intros Code Eval P; unfold genSet in Code; destruct (genInPlace c x e) as [inplace|] eqn:Inplace.
  - inversion Code; subst code; eapply genInPlace_correct; [exact Inplace|exact Eval|exact (set_pool P)|exact (set_layout P)].
  - pose proof (set_destination P) as Dest; pose proof (set_owned P) as Owned.
    destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
    + eapply triple_weaken; [intros t Eq; exact Eq| |eapply genInto_correct; [exact Code|exact Eval|exact Dest|exact (set_layout P)]].
      intros t V; constructor.
      * unfold localRegisters,localRegion; rewrite Alloc; apply full_from_register; eapply rf_weaken; [|exact (rv_frame V)].
        intros q [Eq|Q]; [right; unfold oneReg; symmetry; exact Eq|left; exact Q].
      * unfold localValue,localRM; rewrite Alloc; cbn [operandValue]; rewrite (rv_value V); reflexivity.
    + destruct (simpleOp (leafContext (exprContext c)) e) as [[[r|a]|z]|] eqn:Simple.
      all: try (destruct (gen (genContext c) e RAX (without RAX (pool c))) as [body|] eqn:Gen; [|discriminate]).
      all: try (inversion Code; subst code; eapply triple_bind;
        [exact (@gen_correct (genContext c) w l e (set_layout P) RAX (without RAX (pool c)) d value body Gen Eval Dest)|];
        intros mid V; assert (F : RegFrame (fun r=>In r (pool c)) d mid) by
          (eapply rf_weaken; [apply rax_pool_subset|exact (rv_frame V)]);
        eapply triple_weaken with (Q:=fun t=>LocalStoreResult c x mid value t);
        [intros t Eq; exact Eq|intros out Store; eapply local_after_regFrame; [exact F|apply pool_stack_free|exact Store]|];
        pose proof (@storeRax_correct c x mid value (rv_value V)
          (@localOwned_regFrame (fun r=>In r (pool c)) c x d mid F (@pool_stack_free c) Owned)) as Store;
        unfold storeRax in Store; rewrite Alloc in Store; exact Store).
      inversion Code; subst code; eapply triple_weaken;
        [intros t Eq; exact Eq| |eapply AguaLWordStorePrimitive.AguaLWordStorePrimitive.direct_word_store;
          [reflexivity|eapply simpleOp_ready; [eapply facts_simple;
            [exact (pool_source (set_pool P))|eapply simpleOp_simple; exact Simple|exact Eval]|exact Simple]|unfold localOwned in Owned; rewrite Alloc in Owned; exact Owned]].
      intros t Store; apply local_store_update; apply local_memory_result; [exact Alloc|exact Store].
Qed.
Theorem genSet_error c w l x e d err code : genSet c x e=Some code -> AguaL.evalE e l=AguaL.Error err ->
  SetPre c w l d x e -> Analysis (genContext c) l -> Exits code "ca_error"%string (fun t=>t=d).
Proof.
  intros Code Eval P Analysis; unfold genSet in Code; destruct (genInPlace c x e) as [inplace|] eqn:Inplace.
  - inversion Code; subst code; eapply genInPlace_error; [exact Inplace|exact Eval|exact (set_pool P)|exact (set_layout P)|exact Analysis].
  - pose proof (set_destination P) as Dest; destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
    + eapply genInto_error; [exact Code|exact Eval|exact Dest|exact (set_layout P)|exact Analysis].
    + destruct (simpleOp (leafContext (exprContext c)) e) as [o|] eqn:Simple.
      * exfalso; eapply simple_no_error; [eapply simpleOp_simple; exact Simple|exact Eval].
      * destruct (gen (genContext c) e RAX (without RAX (pool c))) as [body|] eqn:Gen; [|discriminate].
        inversion Code; subst code; apply exits_suffix.
        exact (@gen_error_correct (genContext c) w l e RAX (without RAX (pool c)) d body err Gen Eval Dest (set_layout P) Analysis).
Qed.
Print Assumptions genSet_correct.
Print Assumptions genSet_error.
End AguaLGenSet.

(** Complete storeParams recursion, including allocated parameters and all
    spilled parameters, preserves every incoming ABI register. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLAllocationFacts
  AguaLFunctionEntry AguaLZeroEntry AguaLParameterStep.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaLGenContract AguaLCompileContext
  AguaLLocalTarget AguaLLocalState AguaLAllocationFacts AguaLFunctionEntry AguaLZeroEntry AguaLParameterStep.
Set Implicit Arguments.
Module AguaLRegisterParameters.
Definition ParameterAllocation c i rs := forall j r q,nth_error rs j=Some r ->
  lookupAlloc (i+j)%nat (allocation c)=Some q -> q=r.
Definition parameterSource l i d rs := AguaL.setLocs l (seq i (length rs)) (map (regs d) rs).
Record ParamListResult c l i d rs t : Prop := {
  params_frame : FullFrame (fun _=>False) (localSetMem c d (seq i (length rs))) d t;
  params_locals : LocalsAt c (parameterSource l i d rs) t
}.
Lemma parameter_frames c d mid t x xs :
  FullFrame (fun _=>False) (localRegion c x d) d mid ->
  FullFrame (fun _=>False) (localSetMem c mid xs) mid t ->
  FullFrame (fun _=>False) (localSetMem c d (x::xs)) d t.
Proof.
  intros F G; eapply full_weaken; [| |eapply full_trans; [exact F|exact G]].
  - intros r [R|R]; contradiction.
  - intros q [Q|[y [Y Q]]].
    + exists x; split; [now left|exact Q].
    + exists y; split; [now right|]. rewrite (@localRegion_sp c y d mid (full_regs F RSP ltac:(tauto))) in Q; exact Q.
Qed.
Theorem storeParams_correct rs : forall c i l d, AllocationGood c -> LocalsAt c l d ->
  (i+length rs<=localsCount c)%nat -> (8*Z.of_nat (localsCount c)<=wordModulus)%Z -> ParameterAllocation c i rs ->
  Triple (storeParams c i rs) (fun t=>t=d) (fun t=>ParamListResult c l i d rs t).
Proof.
  induction rs as [|r rs IH]; intros c i l d Good Locals Bound Fit Alloc.
  - cbn [storeParams]; eapply triple_weaken with (Q:=fun t=>t=d); [intros t E; exact E| |apply triple_nil].
    intros t ->; constructor; [apply full_refl|exact Locals].
  - change (Triple (storeParam c i r++storeParams c (i+1) rs) (fun t=>t=d) (fun t=>ParamListResult c l i d (r::rs) t)).
    eapply triple_bind; [apply storeParam_locals; [exact Good|exact Locals|cbn [length] in Bound; lia|exact Fit|]|].
    + intros q Q; apply (Alloc 0 r q); [reflexivity|rewrite Nat.add_0_r; exact Q].
    + intros ds [Store Next]; eapply triple_weaken; [intros t E; exact E| |apply IH; [exact Good|exact Next|cbn [length] in Bound; lia|exact Fit|]].
      * intros t Rest; constructor.
        -- cbn [length seq]; replace (Datatypes.S i) with (i+1)%nat by lia.
           eapply parameter_frames; [exact (param_frame Store)|exact (params_frame Rest)].
        -- pose proof (params_locals Rest) as L; unfold parameterSource in L|-*; cbn [length seq map AguaL.setLocs hd tl].
           replace (Datatypes.S i) with (i+1)%nat by lia.
           assert (Values: map (regs ds) rs=map (regs d) rs).
           { apply map_ext; intro q; apply (full_regs (param_frame Store)); tauto. }
           rewrite Values in L; exact L.
      * intros j r' q R Q; apply (Alloc (Datatypes.S j) r' q); [exact R|].
        replace (i+Datatypes.S j)%nat with (i+1+j)%nat by lia; exact Q.
Qed.
Print Assumptions storeParams_correct.
End AguaLRegisterParameters.

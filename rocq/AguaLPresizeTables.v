(** Sequential source semantics of the three real cons-table presize calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLConsPresize AguaLPow2AtLeast.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLConsPresize AguaLPow2AtLeast.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLPresizeTables.
Definition presizeAmount m input shift := pow2Result (evalBin BShr (len8 m input) (W shift)).
Definition presizePart input shift name tail :=
  Seq (Call [0%nat] "pow2_at_least" [Binary BShr (Len8 input) (Const (W shift))])
    (Seq (Call [1%nat] name [Var 0]) tail).
Definition presizeTablesBody input := presizePart input 6 "app_presize"
  (presizePart input 9 "lam_presize" (presizePart input 10 "forall_presize" (Return [Const (W 0)]))).
Definition presizeTablesFunction input := FunDecl 0 2 (presizeTablesBody input).
Definition presizeTablesMem m input app lam all :=
  let first:=presizeMem m app (presizeAmount m input 6) in
  let second:=presizeMem first lam (presizeAmount m input 9) in
  presizeMem second all (presizeAmount m input 10).

Lemma presize_mem_bytes m a n b : bytes (presizeMem m a n) b=bytes m b.
Proof. unfold presizeMem; destruct (presizeOK m a n); reflexivity. Qed.
Lemma presize_amount_mem m a n input shift :
  presizeAmount (presizeMem m a n) input shift=presizeAmount m input shift.
Proof. unfold presizeAmount,len8; rewrite presize_mem_bytes; reflexivity. Qed.
Local Opaque W U evalBin pow2Result presizeMem len8.

Lemma presize_part_success p fuel input shift name array tail s r t :
  lookup p "pow2_at_least"=Some pow2Function -> lookup p name=Some (presizeFunction array) ->
  step p (exec p fuel) (presizePart input shift name tail) s=Ok (r,t) ->
  step p (exec p fuel) tail
    (setLoc (setLoc (setHeap s (presizeMem (heap s) array (presizeAmount (heap s) input shift)))
      0 (presizeAmount (heap s) input shift)) 1 (W 0))=Ok (r,t).
Proof.
  intros Pow Ps Run; unfold presizePart in Run; cbn [step evalArgs evalE bind] in Run.
  destruct (invoke p (exec p fuel) "pow2_at_least"
    [evalBin BShr (len8 (heap s) input) (W shift)] s) as [[values mid]|err] eqn:First;
    cbn [bind] in Run; [|discriminate].
  destruct (@pow2_invoke_success p fuel "pow2_at_least" (evalBin BShr (len8 (heap s) input) (W shift))
    s values mid Pow First) as [Values Mid]; subst values mid.
  cbn [bind setLocs hd tl] in Run.
  cbn [locals setLoc Nat.eqb] in Run.
  destruct (invoke p (exec p fuel) name
    [pow2Result (evalBin BShr (len8 (heap s) input) (W shift))]
    (setLoc s 0 (pow2Result (evalBin BShr (len8 (heap s) input) (W shift)))))
    as [[values mid]|err] eqn:Second; cbn [bind] in Run; [|discriminate].
  destruct (@presize_invoke_success p fuel name array
    (pow2Result (evalBin BShr (len8 (heap s) input) (W shift)))
    (setLoc s 0 (pow2Result (evalBin BShr (len8 (heap s) input) (W shift)))) values mid Ps Second)
    as [Values Mid]; subst values mid.
  cbn [bind setLocs hd tl] in Run.
  exact Run.
Qed.

Theorem presize_tables_body_success p fuel input app lam all s r t :
  lookup p "pow2_at_least"=Some pow2Function ->
  lookup p "app_presize"=Some (presizeFunction app) ->
  lookup p "lam_presize"=Some (presizeFunction lam) ->
  lookup p "forall_presize"=Some (presizeFunction all) ->
  step p (exec p fuel) (presizeTablesBody input) s=Ok (r,t) ->
  r=Returned [W 0] /\ heap t=presizeTablesMem (heap s) input app lam all.
Proof.
  intros Pow App Lam All Run.
  apply (presize_part_success p fuel input 6 "app_presize" app _ s r t Pow App) in Run.
  apply (presize_part_success p fuel input 9 "lam_presize" lam _ _ r t Pow Lam) in Run.
  apply (presize_part_success p fuel input 10 "forall_presize" all _ _ r t Pow All) in Run.
  cbn [heap setHeap setLoc] in Run.
  rewrite !presize_amount_mem in Run.
  cbn [step evalArgs evalE bind] in Run; inversion Run; subst r t.
  split; [reflexivity|reflexivity].
Qed.

Theorem presize_tables_invoke_success p fuel name input app lam all s values t :
  lookup p name=Some (presizeTablesFunction input) ->
  lookup p "pow2_at_least"=Some pow2Function ->
  lookup p "app_presize"=Some (presizeFunction app) ->
  lookup p "lam_presize"=Some (presizeFunction lam) ->
  lookup p "forall_presize"=Some (presizeFunction all) ->
  invoke p (exec p fuel) name [] s=Ok (values,t) ->
  values=[W 0] /\ t=State (presizeTablesMem (heap s) input app lam all) (locals s).
Proof.
  intros Lookup Pow App Lam All Run.
  destruct (@invoke_body p (exec p fuel) name (presizeTablesFunction input) [] s values t Lookup Run)
    as [r [u [Body [Values State]]]].
  destruct fuel as [|fuel]; [discriminate|].
  destruct (@presize_tables_body_success p fuel input app lam all (AguaL.State (heap s) (localsInit [])) r u
    Pow App Lam All Body) as [R Heap]; subst r.
  cbn [retVal heap] in *; split; [exact Values|rewrite State,Heap; reflexivity].
Qed.
Print Assumptions presize_tables_invoke_success.
End AguaLPresizeTables.

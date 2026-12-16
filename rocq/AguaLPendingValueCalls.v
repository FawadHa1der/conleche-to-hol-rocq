(** The actual check_value_group body loads the type, the value and
    the kind from a live EREC row. Infer, sort, theorem guards and
    definitional equality all use the same visibility and handles. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandle AguaLArenaMemory AguaLArenaPromotionList AguaLFrontIdGet
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteVg
  AguaLEnvPromoteInputs AguaLPendingDecode AguaLPendingReads AguaLPendingPool
  AguaLPendingPhaseB AguaLPendingDecodedCalls
  AguaCheckerSourceProgram AguaCheckerSourcePart007.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandle AguaLArenaMemory AguaLArenaPromotionList AguaLFrontIdGet
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteCv
  AguaLPendingDecode AguaLPendingReads AguaLPendingPhaseB AguaLPendingDecodedCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingValueCalls.

Lemma value_code :
  lookup AguaCheckerSourceProgram "check_value_group" = Some AguaCheckerSourceFn0243.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add bound ld64 invoke run encode decode.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap negb] in H.

Definition type_word group := encode (cvType (cv group)).
Definition value_word group := encode (jv group).
Definition theorem_kind kind := match kind with Thm => true | _ => false end.

Lemma type_field m g group :
  decVG (active m) (Z.to_nat (U g)) = Some group ->
  readWord m (tier0 136) (add g (W 4)) = type_word group.
Proof.
  intro Decode.
  unfold decVG in Decode. destruct (natAt (active m) (Z.to_nat (U g))) as [k|]; [|discriminate].
  destruct (decVK k) as [vk|]; [|discriminate].
  destruct (decCV (active m) (Z.to_nat (U g) + 1)%nat) as [hdr|] eqn:Header; [|discriminate].
  destruct (handleAt ExprKind (active m) (Z.to_nat (U g) + 5)%nat) as [v|]; [|discriminate].
  injection Decode as Old. subst group.
  unfold decCV in Header.
  replace (Z.to_nat (U g) + 1 + 1)%nat with (Z.to_nat (U g) + 2)%nat in Header by lia.
  replace (Z.to_nat (U g) + 1 + 3)%nat with (Z.to_nat (U g) + 4)%nat in Header by lia.
  destruct (handleAt NameKind (active m) (Z.to_nat (U g) + 1)%nat) as [n|]; [|discriminate].
  destruct (hlist NameKind (active m) (Z.to_nat (U g) + 2)%nat) as [ns|]; [|discriminate].
  destruct (handleAt ExprKind (active m) (Z.to_nat (U g) + 4)%nat) as [ty|] eqn:Ty; [|discriminate].
  injection Header as Hdr. subst hdr.
  exact (AguaLEnvPromoteInputs.live_handle _ _ _ _ _ Ty).
Qed.

Lemma flag tag vk :
  decVK (Z.to_nat (U tag)) = Some vk ->
  X64Words.eqb tag (W 1) = theorem_kind vk.
Proof.
  unfold X64Words.eqb. rewrite U_W. change (1 mod wordModulus) with 1.
  pose proof (U_range tag).
  destruct (Z.to_nat (U tag)) as [|[|[|extra]]] eqn:Kind; [| | |discriminate];
    intro Read; injection Read as VK; subst vk; cbn [theorem_kind];
    first [apply Z.eqb_eq; lia | apply Z.eqb_neq; lia].
Qed.

Local Opaque X64Words.eqb.

Lemma pool_run k name args m values t :
  AguaLPendingPool.allowed name = true ->
  run AguaCheckerSourceProgram k name args m = Ok (values,t) ->
  erecP t = erecP m.
Proof.
  intros Safe Call.
  exact (AguaLPendingPool.pool _ _ _ _ _ _ Safe (from_run _ _ _ _ _ _ Call)).
Qed.

Definition head_word := hd (W 0).
Definition Guards k v g value level m t :=
  exists pin pinned reply compared checked,
    run AguaCheckerSourceProgram k "pin_word" [W 53] m = Ok (pin,pinned) /\
    run AguaCheckerSourceProgram k "lvl_eq_c" [level;head_word pin] pinned = Ok (reply,compared) /\
    head_word reply = W 2 /\
    run AguaCheckerSourceProgram k "install_value_guards" [v;add g (W 1);value]
      compared = Ok (checked,t).

Definition Tail k v ty value m t :=
  exists inferred middle equality,
    run AguaCheckerSourceProgram k "infer_type_core" [v;W 0;value] m = Ok (inferred,middle) /\
    run AguaCheckerSourceProgram k "is_def_eq_core" [v;W 0;head_word inferred;ty]
      middle = Ok (equality,t) /\ head_word equality <> W 0.

Definition Trace k v g group m t :=
  exists reset ready inferred middle sorted after tag guarded,
    run AguaCheckerSourceProgram k "iw_reset" [] m = Ok (reset,ready) /\
    ld64 ready (tier0 136) (add g (W 4)) = Ok (type_word group) /\
    ld64 ready (tier0 136) (add g (W 5)) = Ok (value_word group) /\
    run AguaCheckerSourceProgram k "infer_type_core" [v;W 0;type_word group]
      ready = Ok (inferred,middle) /\
    run AguaCheckerSourceProgram k "ensure_sort_core" [v;W 0;head_word inferred]
      middle = Ok (sorted,after) /\
    ld64 after (tier0 136) g = Ok tag /\
    decVK (Z.to_nat (U tag)) = Some (vgKind group) /\
    (if theorem_kind (vgKind group)
     then Guards k v g (value_word group) (head_word sorted) after guarded
     else guarded = after) /\
    Tail k v (type_word group) (value_word group) guarded t.

Theorem check fuel v g group s values t :
  decVG (erecP (heap s)) (Z.to_nat (U g)) = Some group ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_value_group" [v;g] s = Ok (values,t) ->
  values = [W 0] /\ exists k, fuel = Datatypes.S k /\ Trace k v g group (heap s) (heap t).
Proof.
  intros Decode Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ value_code Run) as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn0243 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_reset" [] (heap s)) as [[reset ready]|err]
    eqn:Reset; reduce_body Body; [|discriminate].
  assert (Here : decVG (erecP ready) (Z.to_nat (U g)) = Some group).
  { rewrite (pool_run k "iw_reset" _ _ _ _ eq_refl Reset). exact Decode. }
  destruct (ld64 ready (tier0 136) (add g (W 4))) as [ty|err] eqn:TypeLoad;
    reduce_body Body; [|discriminate].
  destruct (ld64 ready (tier0 136) (add g (W 5))) as [value|err] eqn:ValueLoad;
    reduce_body Body; [|discriminate].
  assert (TypeEq : ty = type_word group).
  { rewrite <- (front_id_ld64 _ _ _ _ TypeLoad). exact (type_field ready g group Here). }
  assert (ValueEq : value = value_word group).
  { rewrite <- (front_id_ld64 _ _ _ _ ValueLoad).
    exact (proj2 (AguaLEnvPromoteVg.original ready g group Here)). }
  subst ty value.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "infer_type_core" [v;W 0;type_word group] ready)
    as [[inferred middle]|err] eqn:Infer; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "ensure_sort_core" [v;W 0;hd (W 0) inferred] middle)
    as [[sorted after]|err] eqn:Sort; reduce_body Body; [|discriminate].
  destruct (ld64 after (tier0 136) g) as [tag|err] eqn:TagLoad; reduce_body Body; [|discriminate].
  assert (There : decVG (erecP after) (Z.to_nat (U g)) = Some group).
  { rewrite (pool_run k "ensure_sort_core" _ _ _ _ eq_refl Sort), (pool_run k "infer_type_core" _ _ _ _ eq_refl Infer). exact Here. }
  assert (Kind : decVK (Z.to_nat (U tag)) = Some (vgKind group)).
  { rewrite <- (front_id_ld64 _ _ _ _ TagLoad).
    exact (proj1 (AguaLEnvPromoteVg.original after g group There)). }
  rewrite (flag _ _ Kind) in Body. reduce_body Body.
  destruct (theorem_kind (vgKind group)) eqn:TheoremCase; reduce_body Body.
  - rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "pin_word" [W 53] after)
      as [[pin pinned]|err] eqn:Pin; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "lvl_eq_c" [hd (W 0) sorted;hd (W 0) pin] pinned)
      as [[reply compared]|err] eqn:Equal; reduce_body Body; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) reply) (W 0)); reduce_body Body; [discriminate|].
    destruct (X64Words.eqb (hd (W 0) reply) (W 1)); reduce_body Body; [discriminate|].
    destruct (X64Words.eqb (hd (W 0) reply) (W 2)) eqn:Two; reduce_body Body; [|discriminate].
    apply X64Words.eqb_spec in Two.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "install_value_guards"
      [v;add g (W 1);value_word group] compared) as [[checked guarded]|err] eqn:Guard;
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "infer_type_core" [v;W 0;value_word group] guarded)
      as [[result beforeEq]|err] eqn:Compute; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "is_def_eq_core"
      [v;W 0;hd (W 0) result;type_word group] beforeEq)
      as [[equality done]|err] eqn:Compare; reduce_body Body; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) equality) (W 0)) eqn:Answer; reduce_body Body.
    { destruct (ld64 done (tier0 136) g) as [kind|err] eqn:Test;
        reduce_body Body; [|discriminate].
      destruct (X64Words.eqb kind (W 1)); reduce_body Body; [discriminate|].
      try rewrite Test in Body. reduce_body Body.
      destruct (X64Words.eqb kind (W 2)); reduce_body Body; discriminate. }
    injection Body as Signal Last. subst sig last values t.
    split; [reflexivity|]. exists k. split; [reflexivity|].
    exists reset,ready,inferred,middle,sorted,after,tag,guarded.
    split; [exact Reset|]. split; [exact TypeLoad|]. split; [exact ValueLoad|].
    split; [exact Infer|]. split; [exact Sort|]. split; [exact TagLoad|]. split; [exact Kind|].
    rewrite TheoremCase. split.
    + exists pin,pinned,reply,compared,checked.
      exact (conj Pin (conj Equal (conj Two Guard))).
    + exists result,beforeEq,equality.
      split; [exact Compute|]. split; [exact Compare|].
      intro Zero. unfold head_word in Zero. rewrite Zero, X64Words.eqb_refl in Answer. discriminate.
  - rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "infer_type_core" [v;W 0;value_word group] after)
      as [[result beforeEq]|err] eqn:Compute; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "is_def_eq_core"
      [v;W 0;hd (W 0) result;type_word group] beforeEq)
      as [[equality done]|err] eqn:Compare; reduce_body Body; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) equality) (W 0)) eqn:Answer; reduce_body Body.
    { destruct (ld64 done (tier0 136) g) as [kind|err] eqn:Test;
        reduce_body Body; [|discriminate].
      destruct (X64Words.eqb kind (W 1)); reduce_body Body; [discriminate|].
      try rewrite Test in Body. reduce_body Body.
      destruct (X64Words.eqb kind (W 2)); reduce_body Body; discriminate. }
    injection Body as Signal Last. subst sig last values t.
    split; [reflexivity|]. exists k. split; [reflexivity|].
    exists reset,ready,inferred,middle,sorted,after,tag,after.
    split; [exact Reset|]. split; [exact TypeLoad|]. split; [exact ValueLoad|].
    split; [exact Infer|]. split; [exact Sort|]. split; [exact TagLoad|]. split; [exact Kind|].
    rewrite TheoremCase. split.
    + reflexivity.
    + exists result,beforeEq,equality.
      split; [exact Compute|]. split; [exact Compare|].
      intro Zero. unfold head_word in Zero. rewrite Zero, X64Words.eqb_refl in Answer. discriminate.
Qed.

Open Scope nat_scope.
Definition Recorded m j pc :=
  exists g i v k s after,
    nth_error (records m) (3*j) = Some g /\
    nth_error (records m) (3*j+1) = Some i /\
    nth_error (records m) (3*j+2) = Some v /\
    Z.to_nat (U i) = pos pc /\ Z.to_nat (U v) = vis pc /\
    records (heap s) = records m /\ erecP (heap s) = erecP m /\ erecP (heap after) = erecP m /\
    decVG (erecP (heap s)) (Z.to_nat (U g)) = Some (vg pc) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S k))
      "check_value_group" [v;g] s = Ok ([W 0],after) /\
    Trace k v g (vg pc) (heap s) (heap after).

Theorem recorded m j pc :
  DecodedCall m j pc -> Recorded m j pc.
Proof.
  intros (g & i & v & fuel & s & values & after & G & I & V & _ & Pos & Vis & Frame &
    Call & Pool & End & Decode).
  destruct (check fuel v g (vg pc) s values after Decode Call) as [Words (k & Fuel & Steps)].
  subst fuel values. exists g,i,v,k,s,after.
  split; [exact G|]. split; [exact I|]. split; [exact V|]. split; [exact Pos|].
  split; [exact Vis|]. split; [exact Frame|]. split; [exact Pool|]. split; [exact End|].
  split; [exact Decode|]. exact (conj Call Steps).
Qed.

End AguaLPendingValueCalls.
Print Assumptions AguaLPendingValueCalls.check.
Print Assumptions AguaLPendingValueCalls.recorded.

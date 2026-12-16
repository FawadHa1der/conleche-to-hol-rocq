(** Leaf writers for inductive records. Successful loads may see prior
    copies; the values read are irrelevant to the preserved prefix. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLEnvPromoteKeep AguaLEnvPromoteStores AguaCheckerSourceProgram
  AguaCheckerSourcePart014 AguaCheckerSourcePart045.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLEnvPromoteKeep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockStores.

Lemma put_code : lookup AguaCheckerSourceProgram "er_put5" = Some AguaCheckerSourceFn0463.
Proof. reflexivity. Qed.
Lemma rule_code : lookup AguaCheckerSourceProgram "rule_copy" = Some AguaCheckerSourceFn1471.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram U W add sub ld64 bound set64 invoke.
Local Ltac reduce_body H :=
  cbn [bind step evalE evalArgs evalBin setHeap heap locals localsInit nth] in H.

Local Ltac stores fuel t code Kept Space Run :=
  let sig := fresh "sig" in let last := fresh "last" in
  let Body := fresh "Body" in let Final := fresh "Final" in
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Run)
    as (sig & last & Body & _ & Final);
  subst t; cbn [heap];
  destruct fuel as [|k]; [discriminate|]; rewrite exec_unroll in Body;
  cbn [AguaCheckerSourceFn0463 AguaCheckerSourceFn1471 body] in Body;
  reduce_body Body;
  repeat match type of Body with
  | context [ld64 ?m ?a ?i] =>
      let w := fresh "w" in destruct (ld64 m a i) as [w|err];
      reduce_body Body; [|discriminate]
  | context [if bound ?address ?array then _ else _] =>
      destruct (bound address array); reduce_body Body; [|discriminate]
  end;
  injection Body as Signal StateEq; subst sig last; cbn [heap setHeap];
  repeat match goal with
  | |- Keep _ (set64 _ _ (add _ (W _)) _) =>
      eapply AguaLEnvPromoteStores.write_after; [|exact Space|lia|lia]
  | |- Keep _ (set64 _ _ _ _) =>
      apply AguaLEnvPromoteKeep.write; [|exact (proj1 Space)]
  end;
  exact Kept.

Theorem put old fuel d a b c e f s values t :
  Keep old (heap s) -> Room old d 5 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "er_put5" [d;a;b;c;e;f] s = Ok (values,t) -> Keep old (heap t).
Proof. intros Kept Space Run. stores fuel t put_code Kept Space Run. Qed.

Theorem rule old fuel d src s values t :
  Keep old (heap s) -> Room old d 11 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rule_copy" [d;src] s = Ok (values,t) -> Keep old (heap t).
Proof. intros Kept Space Run. stores fuel t rule_code Kept Space Run. Qed.
End AguaLPendingBlockStores.
Print Assumptions AguaLPendingBlockStores.put.
Print Assumptions AguaLPendingBlockStores.rule.

(** The inliner preserves the entire dependency closure of intern_nanon.
    Transport any call, including both failure and out-of-fuel, to the
    original checker before invoking its nullary-store theorem. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words AguaL AguaLCommonCalls AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryFind AguaLArenaNullaryAppend
  AguaLArenaNullaryInternModel AguaCheckerNullaryIntern
  AguaCheckerSourcePart025 AguaCheckerSourcePart032 AguaCheckerSourceProgram
  AguaCheckerInlinedPart025 AguaCheckerInlinedPart032 AguaCheckerInlinedProgram.
Import ListNotations X64Words AguaL AguaLCommonCalls AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryFind AguaLArenaNullaryAppend
  AguaLArenaNullaryInternModel.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLCommonNanon.

Inductive NanonClosure : string -> Prop :=
| intern_member : NanonClosure "intern_nanon"
| find_member : NanonClosure "nanon_find"
| push_member : NanonClosure "nanon_push".

Lemma intern_bindings :
  lookup AguaCheckerInlinedProgram "intern_nanon" = Some AguaCheckerSourceFn0824 /\
  lookup AguaCheckerSourceProgram "intern_nanon" = Some AguaCheckerSourceFn0824.
Proof. split; reflexivity. Qed.
Lemma find_bindings :
  lookup AguaCheckerInlinedProgram "nanon_find" = Some AguaCheckerSourceFn1052 /\
  lookup AguaCheckerSourceProgram "nanon_find" = Some AguaCheckerSourceFn1052.
Proof. split; reflexivity. Qed.
Lemma push_bindings :
  lookup AguaCheckerInlinedProgram "nanon_push" = Some AguaCheckerSourceFn1053 /\
  lookup AguaCheckerSourceProgram "nanon_push" = Some AguaCheckerSourceFn1053.
Proof. split; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram AguaCheckerInlinedProgram.
Lemma anonymous_closure :
  CommonCalls AguaCheckerInlinedProgram AguaCheckerSourceProgram NanonClosure.
Proof.
  intros name Choice. destruct Choice.
  - rewrite (proj1 intern_bindings), (proj2 intern_bindings).
    split; [reflexivity|]. intros fd E. injection E as E. subst fd.
    cbn [AguaCheckerSourceFn0824 body CallsIn]. repeat constructor.
  - rewrite (proj1 find_bindings), (proj2 find_bindings).
    split; [reflexivity|]. intros fd E. injection E as E. subst fd.
    cbn [AguaCheckerSourceFn1052 body CallsIn]. repeat constructor.
  - rewrite (proj1 push_bindings), (proj2 push_bindings).
    split; [reflexivity|]. intros fd E. injection E as E. subst fd.
    cbn [AguaCheckerSourceFn1053 body CallsIn]. repeat constructor.
Qed.

Theorem anonymous_run k m :
  run AguaCheckerInlinedProgram k "intern_nanon" [] m =
  run AguaCheckerSourceProgram k "intern_nanon" [] m.
Proof.
  exact (run_common _ _ _ anonymous_closure k "intern_nanon" [] m intern_member).
Qed.

Theorem anonymous_invoke k state :
  invoke AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k) "intern_nanon" [] state =
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "intern_nanon" [] state.
Proof.
  exact (invoke_common _ _ _ anonymous_closure k "intern_nanon" [] state intern_member).
Qed.

Theorem inlined_intern_nanon_correct D fuel state on persistent scratch values final dd :
  NullaryStore anonNode D (constructorKind CAnon) (constructorSchema CAnon)
    (heap state) on persistent scratch ->
  invoke AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram fuel) "intern_nanon" [] state =
    Ok (values,final) ->
  locals final = locals state /\ exists value, values = [value] /\
    let '(h,persistent',scratch') := nullaryInternModel anonNode D (constructorKind CAnon)
      (constructorSchema CAnon) AnonNode dd on persistent scratch in
    decode value = h /\ NullaryStore anonNode D (constructorKind CAnon) (constructorSchema CAnon)
      (heap final) on persistent' scratch'.
Proof.
  rewrite anonymous_invoke.
  exact (checker_intern_nanon_correct D fuel state on persistent scratch values final dd).
Qed.

End AguaLCommonNanon.
Print Assumptions AguaLCommonNanon.anonymous_run.
Print Assumptions AguaLCommonNanon.inlined_intern_nanon_correct.

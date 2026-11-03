(** Exact optimized 32-bit and fixed-half read failure paths. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ExitHoare AguaL AguaLExprFacts AguaLGen AguaLGenObserve
  AguaLGenContract AguaLGenErrorContract AguaLGenIndexErrors.
Import ListNotations X64Words X64 X64ExitHoare AguaLExprFacts AguaLGen AguaLGenObserve
  AguaLGenContract AguaLGenErrorContract AguaLGenIndexErrors.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenNarrowErrors.
Theorem genLd32_error c w l root i ln bs ck : ErrorCorrect c w l i ->
  forall dst fr d n code,Pre c w l d root dst fr -> Layouts (core c) i -> Analysis c l ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) -> AddressFree (allowed dst fr) ln ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  genLd32 (core c) ln bs ck i (gen c i) dst fr=Some code ->
  Exits code "ca_error"%string (fun t=>t=d).
Proof.
  intros IH dst fr d n code P LI Analysis FI SI LnFree Len Fit Failure Skip Code.
  destruct fr as [|tmp rest]; [discriminate|]; unfold genLd32 in Code.
  destruct (regOf (core c) i) as [r|] eqn:Reg.
  - inversion Code; subst code; unfold read32Code; eapply direct_index_guard_error;
      [exact P|exact FI|exact Reg|exact Len|exact Fit|exact Failure|exact Skip].
  - destruct (gen c i dst (tmp::rest)) as [ci|] eqn:GI; [|discriminate].
    cbn [option_map] in Code; inversion Code; subst code; unfold read32Code.
    eapply generated_index_guard_error;
      [exact IH|exact GI|exact P|exact LI|exact Analysis|exact FI|exact SI|exact LnFree|exact Len|exact Fit|exact Failure|exact Skip].
Qed.
Theorem genLd32h_error c w l root i ln bs high ck : ErrorCorrect c w l i ->
  forall dst fr d n code,Pre c w l d root dst fr -> Layouts (core c) i -> Analysis c l ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) -> AddressFree (allowed dst fr) ln ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  genLd32h (core c) ln bs high ck i (gen c i) dst fr=Some code ->
  Exits code "ca_error"%string (fun t=>t=d).
Proof.
  intros IH dst fr d n code P LI Analysis FI SI LnFree Len Fit Failure Skip Code.
  destruct fr as [|tmp rest]; [discriminate|]; unfold genLd32h in Code.
  destruct (regOf (core c) i) as [r|] eqn:Reg.
  - inversion Code; subst code; unfold readHalfCode; eapply direct_index_guard_error;
      [exact P|exact FI|exact Reg|exact Len|exact Fit|exact Failure|exact Skip].
  - destruct (gen c i dst (tmp::rest)) as [ci|] eqn:GI; [|discriminate].
    cbn [option_map] in Code; inversion Code; subst code; unfold readHalfCode.
    eapply generated_index_guard_error;
      [exact IH|exact GI|exact P|exact LI|exact Analysis|exact FI|exact SI|exact LnFree|exact Len|exact Fit|exact Failure|exact Skip].
Qed.
Print Assumptions genLd32h_error.
End AguaLGenNarrowErrors.

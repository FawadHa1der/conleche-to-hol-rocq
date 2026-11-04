(** Bounds-error correspondence for table-relative word loads. The same
    constant displacement and immediate-fit selectors as genLdT are covered. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64RegisterExit AguaL AguaLCompileExpr AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenFramedErrorContract AguaLGenGuardFrames AguaLGenIndexErrorFrames.
Import ListNotations X64Words X64 X64Parse X64RegisterExit AguaLCompileExpr AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenFramedErrorContract AguaLGenGuardFrames AguaLGenIndexErrorFrames.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenTableErrorFrames.
Definition dynamicTable ctx ln off ck i (gi : GenF) dst fr :=
  if Z.of_nat off <? 2^31 then match regOf ctx i with
  | Some r=>Some (checkReg ck r ln++[movRM dst (tdesc r (Z.of_nat off))])
  | None=>option_map (fun ci=>ci++checkReg ck dst ln++[movRM dst (tdesc dst (Z.of_nat off))]) (gi dst fr)
  end else None.
Theorem dynamicTable_error c w l root i ln off ck : FramedErrorCorrect c w l i ->
  forall dst fr d n code,Pre c w l d root dst fr -> Layouts (core c) i -> Analysis c l ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) -> AddressFree (allowed dst fr) ln ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  dynamicTable (core c) ln off ck i (gen c i) dst fr=Some code -> RegExits code "ca_error"%string (allowed dst fr) d.
Proof.
  intros IH dst fr d n code P LI Analysis FI SI LnFree Len Fit Failure Skip Code.
  unfold dynamicTable in Code; destruct (Z.of_nat off <? 2^31); [|discriminate].
  destruct (regOf (core c) i) as [r|] eqn:Reg.
  - inversion Code; subst code; eapply direct_index_guard_error;
      [exact P|exact FI|exact Reg|exact Len|exact Fit|exact Failure|exact Skip].
  - destruct (gen c i dst fr) as [ci|] eqn:GI; [|discriminate].
    cbn [option_map] in Code; inversion Code; subst code.
    eapply generated_index_guard_error;
      [exact IH|exact GI|exact P|exact LI|exact Analysis|exact FI|exact SI|exact LnFree|exact Len|exact Fit|exact Failure|exact Skip].
Qed.
Theorem genLdT_error c w l root i ln off mn ck : FramedErrorCorrect c w l i ->
  forall dst fr d n code,Pre c w l d root dst fr -> Layouts (core c) i -> Analysis c l ->
  Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) -> AddressFree (allowed dst fr) ln ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> Z.of_nat mn<=n ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  genLdT (core c) ln off mn ck i (gen c i) dst fr=Some code -> RegExits code "ca_error"%string (allowed dst fr) d.
Proof.
  intros IH dst fr d n code P LI Analysis FI SI LnFree Len Fit Min Failure Skip Code.
  destruct i.
  { cbn [genLdT] in Code; destruct (Z.of_nat off+8*U w0 <? 2^31); [|discriminate].
    pose proof (Failure w0 eq_refl) as Bad.
    destruct ((U w0 <? Z.of_nat mn) || negb ck) eqn:Omit.
    - apply orb_true_iff in Omit; destruct Omit as [Small|Unchecked].
      + apply Z.ltb_lt in Small; lia.
      + apply negb_true_iff in Unchecked; pose proof (Skip w0 eq_refl Unchecked); lia.
    - inversion Code; subst code; eapply reg_exits_suffix with (code:=[Instruction (Cmp (Mem ln) (Imm (U w0)));jcc CBE "ca_error"%string]);
        eapply constant_check_exits; [exact Len|exact Fit|apply U_range|exact Bad]. }
  all: eapply dynamicTable_error;
    [exact IH|exact P|exact LI|exact Analysis|exact FI|exact SI|exact LnFree|exact Len|exact Fit|exact Failure|exact Skip|exact Code].
Qed.
Print Assumptions genLdT_error.
End AguaLGenTableErrorFrames.

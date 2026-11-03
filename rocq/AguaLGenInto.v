(** Result correspondence for genInto's exact register-conflict selector.
    When a value reads its destination, the actual code evaluates through
    RAX and moves once; both successful values and ca_error are preserved. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64ExitHoare AguaL AguaLExprFacts
  AguaLGen AguaLGenContract AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors AguaLBoundsOnly
  AguaLCompileContext AguaLCompileValues.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64ExitHoare AguaLExprFacts
  AguaLGen AguaLGenContract AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors AguaLBoundsOnly
  AguaLCompileContext AguaLCompileValues.
Set Implicit Arguments.
Module AguaLGenInto.
Definition IntoPre c w l d e r fr := if readsReg (allocation c) r e then
  Pre (genContext c) w l d e RAX (without RAX fr) else Pre (genContext c) w l d e r fr.
Lemma containsReg_member r rs : containsReg r rs=true -> In r rs.
Proof.
  unfold containsReg; rewrite existsb_exists; intros [s [Member Eq]].
  unfold regEq in Eq; destruct (reg_eq_dec r s); [subst s; exact Member|discriminate].
Qed.
Lemma without_member r q rs : In q (without r rs) -> In q rs.
Proof. unfold without; rewrite filter_In; tauto. Qed.
Lemma into_allowed r fr : containsReg RAX fr=true -> forall q,allowed RAX (without RAX fr) q -> allowed r fr q.
Proof.
  intros Contains q [Eq|Member]; right; [subst q; apply containsReg_member,Contains|eapply without_member,Member].
Qed.
Theorem genInto_correct c w l e r fr d v code : genInto c r fr e=Some code ->
  AguaL.evalE e l=AguaL.Ok v -> IntoPre c w l d e r fr -> Layouts (exprContext c) e ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed r fr) d t r v).
Proof.
  unfold genInto,IntoPre; destruct (readsReg (allocation c) r e) eqn:Read; intros G E P L.
  - destruct (containsReg RAX fr) eqn:Contains; [|discriminate].
    destruct (gen (genContext c) e RAX (without RAX fr)) as [body|] eqn:Body; [|discriminate].
    inversion G; subst code; eapply triple_bind.
    + exact (@gen_correct (genContext c) w l e L RAX (without RAX fr) d v body Body E P).
    + intros mid V; eapply triple_weaken with (P:=fun t=>t=mid) (Q:=fun t=>t=setReg mid r (regs mid RAX)).
      * intros; assumption.
      * intros last Eq; subst last; constructor.
        -- eapply frame_continue; [eapply rf_weaken; [apply into_allowed,Contains|exact (rv_frame V)]|apply rf_reg|apply one_allowed].
        -- cbn [regs setReg]; rewrite putReg_same; exact (rv_value V).
      * eapply triple_weaken with (P:=fun t=>setReg t r (regs t RAX)=setReg mid r (regs mid RAX))
          (Q:=fun t=>t=setReg mid r (regs mid RAX));
          [intros t Eq; subst t; reflexivity|intros t Eq; exact Eq|exact (@triple_movRR r RAX (fun t=>t=setReg mid r (regs mid RAX)))].
  - exact (@gen_correct (genContext c) w l e L r fr d v code G E P).
Qed.
Theorem genInto_error c w l e r fr d err code : genInto c r fr e=Some code ->
  AguaL.evalE e l=AguaL.Error err -> IntoPre c w l d e r fr -> Layouts (exprContext c) e -> Analysis (genContext c) l ->
  Exits code "ca_error"%string (fun t=>t=d).
Proof.
  unfold genInto,IntoPre; destruct (readsReg (allocation c) r e) eqn:Read; intros G E P L A.
  - destruct (containsReg RAX fr); [|discriminate].
    destruct (gen (genContext c) e RAX (without RAX fr)) as [body|] eqn:Body; [|discriminate].
    inversion G; subst code; apply exits_suffix; exact (@gen_error_correct (genContext c) w l e RAX (without RAX fr) d body err Body E P L A).
  - exact (@gen_error_correct (genContext c) w l e r fr d code err G E P L A).
Qed.
Theorem genInto_refines c w l e r fr d code : genInto c r fr e=Some code ->
  IntoPre c w l d e r fr -> Layouts (exprContext c) e -> Analysis (genContext c) l ->
  match AguaL.evalE e l with
  | AguaL.Ok v=>Triple code (fun t=>t=d) (fun t=>RegValue (allowed r fr) d t r v)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits code "ca_error"%string (fun t=>t=d) end.
Proof.
  intros G P L A; destruct (AguaL.evalE e l) as [v|err] eqn:E.
  - eapply genInto_correct; eauto.
  - split; [eapply evalE_error_is_bounds,E|eapply genInto_error; eauto].
Qed.
Print Assumptions genInto_refines.
End AguaLGenInto.

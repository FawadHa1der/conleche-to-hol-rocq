(** The concrete axiom checker returns its incoming view only for the two
    source names that add no slots. Every other successful branch returns
    the checked successor from env_push. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax SourceInstallSkel X64Words X64CompilerBin AguaL
  AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaCheckerSourceProgram AguaCheckerSourcePart006 AguaLErecCiWrites
  AguaLPendingPinFrame AguaLPendingInstallFrame AguaLPendingChoice
  AguaLPendingEnvPush AguaLPendingCheckDecl AguaLPendingMachineStep
  AguaLPendingAxiomName AguaLPendingAxiomRecord AguaLPendingAxiomStandard.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecCiWrites AguaLPendingPinFrame
  AguaLPendingChoice AguaLPendingAxiomName.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAxiomWidth.

Lemma code : lookup AguaCheckerSourceProgram "check_decl_axiom" = Some AguaCheckerSourceFn0211.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run ld64 U W add mul X64Words.eqb
  Name_eqb key cell.

Definition width cv : Z :=
  if Name_eqb (cv_name cv) sorryAxName || Name_eqb (cv_name cv) quotSoundName
  then 0 else 1.

Lemma slots cv :
  Z.of_nat (List.length (SourceInstallSkel.predictSlots (DeclAxiom cv))) = width cv.
Proof.
  unfold width, SourceInstallSkel.predictSlots. cbn [SourceInstallSkel.declCSkels].
  destruct (Name_eqb (cv_name cv) sorryAxName || Name_eqb (cv_name cv) quotSoundName);
    reflexivity.
Qed.

Lemma width_other base i cv j :
  ContextAt base i (DeclAxiom cv) -> Name_eqb (cv_name cv) quotSoundName = false ->
  In j [32%nat;33%nat;42%nat;45%nat;46%nat] ->
  X64Words.eqb (key base i) (cell base j) = true -> width cv = 1.
Proof.
  intros Source NotQuot Member Hit. unfold width. rewrite NotQuot.
  destruct (Name_eqb (cv_name cv) sorryAxName) eqn:Sorry; [|reflexivity].
  rewrite (AguaLPendingAxiomName.different base i cv j Source Sorry Member) in Hit. discriminate.
Qed.

Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp negb evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc Nat.eqb hd tl] in H.

Local Ltac finish_push H sig :=
  rewrite invoke_from_run in H; cbn [heap setLoc] in H;
  match type of H with
  | context [run ?p ?k "env_push" ?args ?m] =>
      let pushed := fresh "pushed" in let next := fresh "next" in
      let Push := fresh "Push" in let Emit := fresh "Emit" in let Done := fresh "Done" in
      destruct (run p k "env_push" args m) as [[pushed next]|err] eqn:Push;
      reduce_body H; [|discriminate];
      injection H as Emit Done; subst sig;
      exact (proj2 (AguaLPendingEnvPush.push _ _ _ _ _ _
        (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Push)))
  end.

Theorem checked base i cv v fuel s values t :
  ContextAt base i (DeclAxiom cv) -> Frame base (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_decl_axiom" [W (Z.of_nat i);v] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + width cv.
Proof.
  intros Source Before Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Call)
    as (signal & last & H & Result & _).
  rewrite Result.
  destruct fuel as [|k]; [rewrite exec_zero in H; discriminate|].
  rewrite exec_unroll in H. cbn [AguaCheckerSourceFn0211 body] in H. reduce_body H.
  rewrite invoke_from_run in H. cbn [heap] in H.
  destruct (run AguaCheckerSourceProgram k "erec_ci" [W (Z.of_nat i);W 0] (heap s))
    as [[ci m1]|err] eqn:CI; reduce_body H; [|discriminate].
  pose proof (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ CI) as CiCall.
  assert (F1 : Frame base m1) by
    exact (preserve "erec_ci" _ _ _ _ _ base eq_refl eq_refl CiCall Before).
  set (ptr := hd (W 0) ci) in *.
  destruct (ld64 m1 (tier0 136) (add ptr (W 1))) as [name|err] eqn:Load;
    reduce_body H; [|discriminate].
  assert (Key : name = key base i) by
    exact (AguaLPendingAxiomRecord.loaded base k (W (Z.of_nat i)) (W 0)
      (State (heap s) (localsInit [])) ci (State m1 (localsInit [])) name Before CiCall Load).
  subst name.
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "pin_at" [W 4] m1)
    as [[p4 m4]|err] eqn:Pin4; reduce_body H; [|discriminate].
  destruct (pin_read base k m1 4%nat _ _ F1 Pin4) as [Four Same4]. subst p4 m4.
  reduce_body H. rewrite (AguaLPendingAxiomName.compare _ _ _ _ _ Source quot_pin) in H.
  destruct (Name_eqb (cv_name cv) quotSoundName) eqn:Quot; reduce_body H.
  - rewrite invoke_from_run in H. cbn [heap setLoc] in H.
    destruct (run AguaCheckerSourceProgram k "rom_basis_decls" [W 4] m1)
      as [[decls m2]|err] eqn:Basis; reduce_body H; [|discriminate].
    destruct (U (hd (W 0) (tl decls)) <=? U (W 4)); reduce_body H; [discriminate|].
    destruct (ld64 m2 (tier0 200) (add (hd (W 0) decls) (W 4))) as [target|err];
      reduce_body H; [|discriminate].
    rewrite invoke_from_run in H. cbn [heap setLoc] in H.
    destruct (run AguaCheckerSourceProgram k "ci_canon_eq" [ptr;target] m2)
      as [[canon m3]|err]; reduce_body H; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) canon) (W 0)); reduce_body H; [discriminate|].
    injection H as Emit Done. subst signal. unfold width. rewrite Quot, orb_true_r, Z.add_0_r.
    reflexivity.
  - rewrite invoke_from_run in H. cbn [heap setLoc] in H.
    destruct (run AguaCheckerSourceProgram k "check_constant_val" [v;add ptr (W 1)] m1)
      as [[checks m2]|err] eqn:Check; reduce_body H; [|discriminate].
    assert (F2 : Frame base m2) by
      exact (preserve "check_constant_val" _ _ _ _ _ base eq_refl eq_refl
        (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Check) F1).
    assert (RecordName : readWord m2 (tier0 136) (add ptr (W 1)) = key base i).
    { unfold readWord. rewrite (AguaLPendingAxiomStandard.checked_words _ _ _ _ _ Check).
      exact (front_id_ld64 _ _ _ _ Load). }
    rewrite invoke_from_run in H. cbn [heap setLoc] in H.
    destruct (run AguaCheckerSourceProgram k "std_axiom_ok" [v;add ptr (W 1)] m2)
      as [[std m3]|err] eqn:Std; reduce_body H; [|discriminate].
    assert (F3 : Frame base m3) by
      exact (preserve "std_axiom_ok" _ _ _ _ _ base eq_refl eq_refl
        (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Std) F2).
    destruct (X64Words.eqb (hd (W 0) std) (W 0)) eqn:Zero; reduce_body H.
    2: { assert (One : width cv = 1).
         { unfold width. rewrite Quot. destruct (Name_eqb (cv_name cv) sorryAxName) eqn:Sorry;
             [|reflexivity].
           rewrite (AguaLPendingAxiomStandard.sorry_fails _ _ _ _ _ _ _ _ _
             Source F2 RecordName Sorry Std) in Zero.
           cbn [hd] in Zero. rewrite X64Words.eqb_refl in Zero. discriminate. }
         rewrite One. finish_push H signal. }
    rewrite invoke_from_run in H. cbn [heap setLoc] in H.
    destruct (run AguaCheckerSourceProgram k "pin_at" [W 42] m3)
      as [[p42 m42]|err] eqn:Pin42; reduce_body H; [|discriminate].
    destruct (pin_read base k m3 42%nat _ _ F3 Pin42) as [P42 Same42]. subst p42 m42.
    reduce_body H.
    destruct (X64Words.eqb (key base i) (cell base 42)) eqn:Trust; reduce_body H.
    + rewrite (width_other base i cv 42%nat Source Quot ltac:(cbn; auto) Trust).
      rewrite invoke_from_run in H. cbn [heap setLoc] in H.
      destruct (run AguaCheckerSourceProgram k "trust_compiler_ok" [v;add ptr (W 1)] m3)
        as [[trusted mTrust]|err]; reduce_body H; [|discriminate].
      destruct (X64Words.eqb (hd (W 0) trusted) (W 0)); reduce_body H; [discriminate|].
      finish_push H signal.
    + rewrite invoke_from_run in H. cbn [heap setLoc] in H.
      destruct (run AguaCheckerSourceProgram k "pin_at" [W 45] m3)
        as [[p45 m45]|err] eqn:Pin45; reduce_body H; [|discriminate].
      destruct (pin_read base k m3 45%nat _ _ F3 Pin45) as [P45 Same45]. subst p45 m45.
      reduce_body H. rewrite invoke_from_run in H. cbn [heap setLoc] in H.
      destruct (run AguaCheckerSourceProgram k "pin_at" [W 46] m3)
        as [[p46 m46]|err] eqn:Pin46; reduce_body H; [|discriminate].
      destruct (pin_read base k m3 46%nat _ _ F3 Pin46) as [P46 Same46]. subst p46 m46.
      reduce_body H.
      destruct (X64Words.eqb (key base i) (cell base 45)) eqn:NatHit; reduce_body H.
      * rewrite (width_other base i cv 45%nat Source Quot ltac:(cbn; auto 8) NatHit).
        rewrite invoke_from_run in H. cbn [heap setLoc] in H.
        destruct (run AguaCheckerSourceProgram k "of_reduce_ax_ok" [v;add ptr (W 1)] m3)
          as [[ok mReduce]|err]; reduce_body H; [|discriminate].
        destruct (X64Words.eqb (hd (W 0) ok) (W 0)); reduce_body H; [discriminate|].
        finish_push H signal.
      * destruct (X64Words.eqb (key base i) (cell base 46)) eqn:BoolHit; reduce_body H.
        -- rewrite (width_other base i cv 46%nat Source Quot ltac:(cbn; auto 8) BoolHit).
           rewrite invoke_from_run in H. cbn [heap setLoc] in H.
           destruct (run AguaCheckerSourceProgram k "of_reduce_ax_ok" [v;add ptr (W 1)] m3)
             as [[ok mReduce]|err]; reduce_body H; [|discriminate].
           destruct (X64Words.eqb (hd (W 0) ok) (W 0)); reduce_body H; [discriminate|].
           finish_push H signal.
        -- rewrite invoke_from_run in H. cbn [heap setLoc] in H.
           destruct (run AguaCheckerSourceProgram k "pin_at" [W 32] m3)
             as [[p32 m32]|err] eqn:Pin32; reduce_body H; [|discriminate].
           assert (F32 : Frame base m32) by
             exact (preserve "pin_at" _ _ _ _ _ base eq_refl eq_refl
               (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Pin32) F3).
           rewrite invoke_from_run in H. cbn [heap setLoc] in H.
           destruct (run AguaCheckerSourceProgram k "pin_at" [W 33] m32)
             as [[p33 m33]|err] eqn:Pin33; reduce_body H; [|discriminate].
           assert (F33 : Frame base m33) by
             exact (preserve "pin_at" _ _ _ _ _ base eq_refl eq_refl
               (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Pin33) F32).
           destruct (X64Words.eqb (key base i) (hd (W 0) p32)); reduce_body H; [discriminate|].
           destruct (X64Words.eqb (key base i) (hd (W 0) p33)); reduce_body H; [discriminate|].
           rewrite invoke_from_run in H. cbn [heap setLoc] in H.
           destruct (run AguaCheckerSourceProgram k "pin_at" [W 13] m33)
             as [[p13 m13]|err] eqn:Pin13; reduce_body H; [|discriminate].
           destruct (pin_read base k m33 13%nat _ _ F33 Pin13) as [P13 Same13]. subst p13 m13.
           reduce_body H. rewrite (AguaLPendingAxiomName.compare _ _ _ _ _ Source sorry_pin) in H.
           destruct (Name_eqb (cv_name cv) sorryAxName) eqn:Sorry; reduce_body H; [|discriminate].
           injection H as Emit Done. subst signal. unfold width. rewrite Sorry, Quot, Z.add_0_r.
           reflexivity.
Qed.

Lemma skip_ind : X64Words.eqb (W 1) (W 6) = false.
Proof. vm_compute. reflexivity. Qed.

Theorem axiom base i cv v :
  ContextAt base i (DeclAxiom cv) ->
  AguaLPendingMachineStep.Exceptional base i (DeclAxiom cv) v.
Proof.
  intros Source fuel s values t [Before _] Call.
  rewrite slots.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingCheckDecl.code Call)
    as (signal & last & H & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in H; discriminate|].
  rewrite exec_unroll in H. cbn [AguaCheckerSourceFn0210 body] in H.
  set (idx := W (Z.of_nat i)) in *. reduce_body H.
  destruct (ld64 (heap s) (tier0 67) (add (W 1) (mul (W 8) idx)))
    as [actual|err] eqn:Loaded; reduce_body H; [|discriminate].
  assert (Read : actual = declWord base idx 1).
  { exact (AguaLPendingPinFrame.field base _ _ _ Before Loaded). }
  assert (Tag : declWord base idx 1 = W 1).
  { exact (AguaLPendingCheckDecl.tag _ _ _ Source). }
  rewrite Read, Tag, skip_ind in H. reduce_body H.
  rewrite X64Words.eqb_refl in H. reduce_body H.
  match type of H with
  | context [invoke ?p ?e "check_decl_axiom" ?args ?start] =>
      destruct (invoke p e "check_decl_axiom" args start) as [[ret after]|err] eqn:Action;
      reduce_body H; [|discriminate];
      injection H as Emit Done; subst signal; rewrite Result;
      exact (checked base i cv v k start ret after Source Before Action)
  end.
Qed.

End AguaLPendingAxiomWidth.
Print Assumptions AguaLPendingAxiomWidth.slots AguaLPendingAxiomWidth.checked
  AguaLPendingAxiomWidth.axiom.

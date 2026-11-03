(** Structural correctness of the actual compileE function for arbitrary
    scalar trees (constants, locals, globals, lengths, all nine binary
    operators and all six comparisons), including in-place, simple-operand
    and recursive spill branches.
    Memory/stack representation obligations are explicit finite observations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Memory X64MemoryOwnership
  X64Layout X64Hoare X64Ownership X64Frames X64CompilerBin AguaL AguaLCompilerLeaf
  AguaLOperands AguaLCompilerCompose AguaLCompilerSimple AguaLCompilerObserved
  AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLExprInputs AguaLArithmetic AguaLCompilerCompare AguaLCompilerBool AguaLCompilerCmp.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Memory X64MemoryOwnership
  X64Layout X64Hoare X64Ownership X64Frames X64CompilerBin AguaLCompilerLeaf
  AguaLOperands AguaLCompilerCompose AguaLCompilerSimple AguaLCompilerObserved
  AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLExprInputs AguaLArithmetic AguaLCompilerCompare AguaLCompilerBool AguaLCompilerCmp.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScalar.
Lemma simpleOp_simple ctx e o : simpleOp ctx e=Some o -> isSimple e=true.
Proof. destruct e; cbn [simpleOp isSimple]; intro H; try reflexivity; discriminate. Qed.
Lemma cmpIn_simple ctx c a b cc i : cmpIn ctx c a b=Some (cc,i) -> isSimple a=true /\ isSimple b=true.
Proof.
  unfold cmpIn; destruct (simpleOp (leafContext ctx) a) as [oa|] eqn:A; [|discriminate].
  destruct (simpleOp (leafContext ctx) b) as [ob|] eqn:B; [|destruct oa; discriminate].
  intro H; split; eapply simpleOp_simple; eauto.
Qed.
Lemma cmpSimple_simple ctx b code : cmpSimple ctx b=Some code -> isSimple b=true.
Proof. destruct b; cbn [cmpSimple simpleOp loadInto isSimple]; intro H; try reflexivity; discriminate. Qed.
Lemma cmpSimple_complex ctx b : cmpSimple ctx b=None -> isSimple b=false.
Proof.
  destruct b; cbn [cmpSimple simpleOp loadInto isSimple]; intro H; try reflexivity; try discriminate.
  unfold cmpSimple,simpleOp,loadInto in H; destruct (fitsImm32 w); discriminate.
Qed.
Theorem compileE_scalar_correct ctx l e : Scalar e ->
  forall k budget d v,
  AguaL.evalE e l=AguaL.Ok v -> (k+tempsE e<=budget)%nat ->
  (8*Z.of_nat (localCount ctx+budget)<=wordModulus)%Z ->
  Reserves (regs d RSP) (localCount ctx) budget d ->
  Inputs (leafContext ctx) l d e ->
  ProtectedLeaves (leafContext ctx) e d (tempRegion (regs d RSP) (localCount ctx) k (tempsE e)) ->
  Triple (compileE ctx e k) (fun t=>t=d)
    (fun t=>ValueFrame (tempRegion (regs d RSP) (localCount ctx) k (tempsE e)) d t v).
Proof.
  intro Ar; induction Ar as [e Simple|op a b ArA IHA ArB IHB|c a b ArA IHA ArB IHB];
    intros k budget d v Eval Bound Fit Reserve Input Protect.
  - apply compile_leaf_frame; [exact Simple|eapply inputs_simple; eauto].
  - cbn [AguaL.evalE] in Eval.
    destruct (AguaL.evalE a l) as [va|err] eqn:EA; [|discriminate].
    destruct (AguaL.evalE b l) as [vb|err] eqn:EB; [|discriminate].
    cbn [AguaL.bind] in Eval; inversion Eval; subst v.
    apply inputs_binary in Input; destruct Input as [IA IB].
    apply protected_binary in Protect; destruct Protect as [PA PB].
    cbn [compileE]. destruct (binSimple (leafContext ctx) op b) as [cs|] eqn:Choice.
    + pose proof (@binSimple_some_isSimple (leafContext ctx) op b cs Choice) as Simple.
      cbn [tempsE] in Bound,PA,PB|-*; rewrite Simple in Bound,PA,PB|-*.
      pose proof (IHA k budget d va eq_refl Bound Fit Reserve IA PA) as A.
      intros p h pos s K Code Same N; subst s.
      eapply A; [eapply segment_app_left; exact Code|reflexivity|].
      intros da FA.
      assert (RB : Ready (leafContext ctx) b da vb).
      { eapply inputs_simple; [eapply inputs_frame; [exact IB|exact PB|exact (value_frame FA)]|exact Simple|exact EB]. }
      eapply binSimple_observed; [exact Choice|exact RB|eapply segment_app_right; exact Code|reflexivity|].
      intros out FB.
      assert (V : ValueFrame (tempRegion (regs d RSP) (localCount ctx) k (tempsE a)) d out (evalBin op va vb)).
      { constructor; [eapply frame_empty_right; [exact (value_frame FA)|exact (value_frame FB)]|].
        rewrite <-(value_rax FA); exact (value_rax FB). }
      specialize (N out V); rewrite List.length_app in N.
      replace (pos+(List.length (compileE ctx a k)+List.length cs))%nat with
        (pos+List.length (compileE ctx a k)+List.length cs)%nat in N by lia; exact N.
    + pose proof (@binSimple_none_isComplex (leafContext ctx) op b Choice) as Complex.
      cbn [tempsE] in Bound,PA,PB|-*; rewrite Complex in Bound,PA,PB|-*.
      set (Fa:=tempRegion (regs d RSP) (localCount ctx) k (tempsE a)).
      set (Fb:=tempRegion (regs d RSP) (localCount ctx) (k+1) (tempsE b)).
      set (Froot:=tempRegion (regs d RSP) (localCount ctx) k (Nat.max (tempsE a) (1+tempsE b))).
      set (sa:=tmpAddr (regs d RSP) (localCount ctx) k).
      assert (Left : forall q,Fa q -> Froot q).
      { apply temp_mono; [lia|]. pose proof (Nat.le_max_l (tempsE a) (1+tempsE b)); lia. }
      assert (Right : forall q,Fb q -> Froot q).
      { apply temp_mono; [lia|]. pose proof (Nat.le_max_r (tempsE a) (1+tempsE b)); lia. }
      assert (Spill : forall q,region sa 8 q -> Froot q).
      { intros q Q; apply temp_one in Q. eapply temp_mono; [| |exact Q]; lia. }
      assert (BA : (k+tempsE a<=budget)%nat) by (pose proof (Nat.le_max_l (tempsE a) (1+tempsE b)); lia).
      assert (BB : (k+1+tempsE b<=budget)%nat) by (pose proof (Nat.le_max_r (tempsE a) (1+tempsE b)); lia).
      assert (PAA : ProtectedLeaves (leafContext ctx) a d Fa) by (eapply protectedLeaves_mono; eauto).
      pose proof (IHA k budget d va eq_refl BA Fit Reserve IA PAA) as A.
      pose proof (@triple_keeps _ _ _ d eq_refl A) as AK.
      intros p h pos s K Code Same N; subst s; unfold fallbackBin in Code.
      eapply AK; [eapply segment_app_left; exact Code|reflexivity|].
      intros da [FA KeepA].
      assert (AddrA : addr da (slot RSP (tmpOff (localCount ctx) k))=sa).
      { rewrite (slot_rsp_frame _ (value_frame FA)),tmpAddr_slot; reflexivity. }
      assert (OwnedA : exists old,load 8 (dmem da) (addr da (slot RSP (tmpOff (localCount ctx) k)))=Some old).
      { rewrite AddrA; eapply reserves_keeps; [exact Reserve|exact KeepA|lia]. }
      pose proof (@segment_app_right p pos (compileE ctx a k) _ Code) as Tail.
      cbn [List.app] in Tail. destruct OwnedA as [old OA].
      eapply ev_movMR; [eapply segment_instruction; exact Tail|exact OA|].
      change (Eventually (hostExecutable h) K
        (State (saved da (tmpOff (localCount ctx) k)) (addrOf h (Datatypes.S (pos+List.length (compileE ctx a k)))))).
      set (ds:=saved da (tmpOff (localCount ctx) k)).
      assert (FS : Frame (union Fa (region sa 8)) d ds).
      { eapply frame_trans; [exact (value_frame FA)|].
        unfold ds,saved; rewrite AddrA; apply frame_store. }
      assert (KeepS : Keeps d ds).
      { eapply keeps_trans; [exact KeepA|]. apply store_ownership. }
      assert (SP : regs ds RSP=regs d RSP) by (apply (frame_rsp FS)).
      assert (InputS : Inputs (leafContext ctx) l ds b).
      { eapply inputs_frame; [exact IB| |exact FS].
        eapply protectedLeaves_mono; [|exact PB]. unfold union; intros q [Q|Q]; [apply Left,Q|apply Spill,Q]. }
      assert (ProtectS : ProtectedLeaves (leafContext ctx) b ds Fb).
      { eapply protectedLeaves_frame; [exact FS|]. eapply protectedLeaves_mono; [exact Right|exact PB]. }
      assert (ReserveS : Reserves (regs ds RSP) (localCount ctx) budget ds).
      { rewrite SP; eapply reserves_keeps; eauto. }
      assert (B : Triple (compileE ctx b (k+1)) (fun t=>t=ds) (fun t=>ValueFrame Fb ds t vb)).
      { unfold Fb in ProtectS|-*. rewrite <-SP in ProtectS|-*.
        apply (IHB (k+1)%nat budget ds vb eq_refl BB Fit ReserveS InputS ProtectS). }
      pose proof (segment_tail Tail) as Body.
      eapply B; [eapply segment_app_left; exact Body|reflexivity|].
      intros db FB.
      assert (AddrB : addr db (slot RSP (tmpOff (localCount ctx) k))=sa).
      { rewrite (slot_rsp_frame _ (value_frame FB)); exact AddrA. }
      assert (SavedValue : load 8 (dmem db) (addr db (slot RSP (tmpOff (localCount ctx) k)))=Some (U va)).
      { rewrite AddrB.
        rewrite (@frame_load Fb ds db sa 8 (value_frame FB)).
        - unfold ds,saved; cbn [dmem setMem]; rewrite <-AddrA,load_store_word,(value_rax FA); reflexivity.
        - unfold Fb,sa. apply temp_spill_disjoint. repeat rewrite Nat2Z.inj_add in *; lia. }
      eapply (@reloadBin_correct op (tmpOff (localCount ctx) k) db va vb SavedValue (value_rax FB));
        [eapply segment_app_right; exact Body|reflexivity|].
      intros out FO.
      assert (FinalFrame : Frame Froot d out).
      { eapply frame_weaken; [|eapply frame_trans; [eapply frame_trans; [exact FS|exact (value_frame FB)]|exact (value_frame FO)]].
        unfold union,emptyRegion; intros q [[[Q|Q]|Q]|Q]; auto; contradiction. }
      specialize (N out (Build_ValueFrame FinalFrame (value_rax FO))).
      unfold fallbackBin,reloadBin in N; rewrite !List.length_app in N; cbn [List.length] in N.
      unfold reloadBin; rewrite List.length_app; cbn [List.length].
      replace (Datatypes.S (pos+List.length (compileE ctx a k))+List.length (compileE ctx b (k+1))+(2+List.length (binCode op)))%nat
        with (pos+(List.length (compileE ctx a k)+(1+(List.length (compileE ctx b (k+1))+(2+List.length (binCode op))))))%nat by lia.
      exact N.
  - cbn [AguaL.evalE] in Eval.
    destruct (AguaL.evalE a l) as [va|err] eqn:EA; [|discriminate].
    destruct (AguaL.evalE b l) as [vb|err] eqn:EB; [|discriminate].
    cbn [AguaL.bind] in Eval; inversion Eval; subst v.
    apply inputs_compare in Input; destruct Input as [IA IB].
    apply protected_compare in Protect; destruct Protect as [PA PB].
    cbn [compileE]. destruct (cmpIn ctx c a b) as [[cc i]|] eqn:InChoice.
    + destruct (@cmpIn_simple ctx c a b cc i InChoice) as [SA SB].
      pose proof (@inputs_simple (leafContext ctx) l d a va IA SA EA) as RA.
      pose proof (@inputs_simple (leafContext ctx) l d b vb IB SB EB) as RB.
      eapply triple_weaken with (Q:=fun t=>ValueFrame emptyRegion d t (boolWord (AguaL.evalCmp c va vb)));
        [intros t T; exact T| |].
      * intros t T; eapply value_weaken with (A:=emptyRegion); [unfold emptyRegion; tauto|exact T].
      * eapply cmpIn_correct; eauto.
    + destruct (cmpSimple ctx b) as [cs|] eqn:SimpleChoice.
      * pose proof (@cmpSimple_simple ctx b cs SimpleChoice) as Simple.
        cbn [tempsE] in Bound,PA,PB|-*; rewrite Simple in Bound,PA,PB|-*.
        pose proof (IHA k budget d va eq_refl Bound Fit Reserve IA PA) as A.
        intros p h pos s K Code Same N; subst s.
        eapply A; [eapply segment_app_left; exact Code|reflexivity|].
        intros da FA.
        assert (RB : Ready (leafContext ctx) b da vb).
        { eapply inputs_simple; [eapply inputs_frame; [exact IB|exact PB|exact (value_frame FA)]|exact Simple|exact EB]. }
        eapply cmpSimple_correct; [exact SimpleChoice|exact RB|eapply segment_app_right; exact Code|reflexivity|].
        intros out FB.
        assert (V : ValueFrame (tempRegion (regs d RSP) (localCount ctx) k (tempsE a)) d out (boolWord (AguaL.evalCmp c va vb))).
        { constructor; [eapply frame_empty_right; [exact (value_frame FA)|exact (value_frame FB)]|].
          rewrite <-(value_rax FA); exact (value_rax FB). }
        specialize (N out V); rewrite List.length_app in N.
        replace (pos+(List.length (compileE ctx a k)+List.length (cs++materialize (cmpCC c))))%nat with
          (pos+List.length (compileE ctx a k)+List.length (cs++materialize (cmpCC c)))%nat in N by lia; exact N.
      * pose proof (@cmpSimple_complex ctx b SimpleChoice) as Complex.
      cbn [tempsE] in Bound,PA,PB|-*; rewrite Complex in Bound,PA,PB|-*.
      set (Fa:=tempRegion (regs d RSP) (localCount ctx) k (tempsE a)).
      set (Fb:=tempRegion (regs d RSP) (localCount ctx) (k+1) (tempsE b)).
      set (Froot:=tempRegion (regs d RSP) (localCount ctx) k (Nat.max (tempsE a) (1+tempsE b))).
      set (sa:=tmpAddr (regs d RSP) (localCount ctx) k).
      assert (Left : forall q,Fa q -> Froot q).
      { apply temp_mono; [lia|]. pose proof (Nat.le_max_l (tempsE a) (1+tempsE b)); lia. }
      assert (Right : forall q,Fb q -> Froot q).
      { apply temp_mono; [lia|]. pose proof (Nat.le_max_r (tempsE a) (1+tempsE b)); lia. }
      assert (Spill : forall q,region sa 8 q -> Froot q).
      { intros q Q; apply temp_one in Q. eapply temp_mono; [| |exact Q]; lia. }
      assert (BA : (k+tempsE a<=budget)%nat) by (pose proof (Nat.le_max_l (tempsE a) (1+tempsE b)); lia).
      assert (BB : (k+1+tempsE b<=budget)%nat) by (pose proof (Nat.le_max_r (tempsE a) (1+tempsE b)); lia).
      assert (PAA : ProtectedLeaves (leafContext ctx) a d Fa) by (eapply protectedLeaves_mono; eauto).
      pose proof (IHA k budget d va eq_refl BA Fit Reserve IA PAA) as A.
      pose proof (@triple_keeps _ _ _ d eq_refl A) as AK.
      intros p h pos s K Code Same N; subst s.
      change (Segment p pos (compileE ctx a k++[movMR (tmp ctx k) RAX]++compileE ctx b (k+1)++reloadCmp c (tmpOff (localCount ctx) k))) in Code.
      eapply AK; [eapply segment_app_left; exact Code|reflexivity|].
      intros da [FA KeepA].
      assert (AddrA : addr da (slot RSP (tmpOff (localCount ctx) k))=sa).
      { rewrite (slot_rsp_frame _ (value_frame FA)),tmpAddr_slot; reflexivity. }
      assert (OwnedA : exists old,load 8 (dmem da) (addr da (slot RSP (tmpOff (localCount ctx) k)))=Some old).
      { rewrite AddrA; eapply reserves_keeps; [exact Reserve|exact KeepA|lia]. }
      pose proof (@segment_app_right p pos (compileE ctx a k) _ Code) as Tail.
      cbn [List.app] in Tail. destruct OwnedA as [old OA].
      eapply ev_movMR; [eapply segment_instruction; exact Tail|exact OA|].
      change (Eventually (hostExecutable h) K
        (State (saved da (tmpOff (localCount ctx) k)) (addrOf h (Datatypes.S (pos+List.length (compileE ctx a k)))))).
      set (ds:=saved da (tmpOff (localCount ctx) k)).
      assert (FS : Frame (union Fa (region sa 8)) d ds).
      { eapply frame_trans; [exact (value_frame FA)|].
        unfold ds,saved; rewrite AddrA; apply frame_store. }
      assert (KeepS : Keeps d ds).
      { eapply keeps_trans; [exact KeepA|]. apply store_ownership. }
      assert (SP : regs ds RSP=regs d RSP) by (apply (frame_rsp FS)).
      assert (InputS : Inputs (leafContext ctx) l ds b).
      { eapply inputs_frame; [exact IB| |exact FS].
        eapply protectedLeaves_mono; [|exact PB]. unfold union; intros q [Q|Q]; [apply Left,Q|apply Spill,Q]. }
      assert (ProtectS : ProtectedLeaves (leafContext ctx) b ds Fb).
      { eapply protectedLeaves_frame; [exact FS|]. eapply protectedLeaves_mono; [exact Right|exact PB]. }
      assert (ReserveS : Reserves (regs ds RSP) (localCount ctx) budget ds).
      { rewrite SP; eapply reserves_keeps; eauto. }
      assert (B : Triple (compileE ctx b (k+1)) (fun t=>t=ds) (fun t=>ValueFrame Fb ds t vb)).
      { unfold Fb in ProtectS|-*. rewrite <-SP in ProtectS|-*.
        apply (IHB (k+1)%nat budget ds vb eq_refl BB Fit ReserveS InputS ProtectS). }
      pose proof (segment_tail Tail) as Body.
      eapply B; [eapply segment_app_left; exact Body|reflexivity|].
      intros db FB.
      assert (AddrB : addr db (slot RSP (tmpOff (localCount ctx) k))=sa).
      { rewrite (slot_rsp_frame _ (value_frame FB)); exact AddrA. }
      assert (SavedValue : load 8 (dmem db) (addr db (slot RSP (tmpOff (localCount ctx) k)))=Some (U va)).
      { rewrite AddrB.
        rewrite (@frame_load Fb ds db sa 8 (value_frame FB)).
        - unfold ds,saved; cbn [dmem setMem]; rewrite <-AddrA,load_store_word,(value_rax FA); reflexivity.
        - unfold Fb,sa. apply temp_spill_disjoint. repeat rewrite Nat2Z.inj_add in *; lia. }
      eapply (@reloadCmp_correct c (tmpOff (localCount ctx) k) db va vb SavedValue (value_rax FB));
        [eapply segment_app_right; exact Body|reflexivity|].
      intros out FO.
      assert (FinalFrame : Frame Froot d out).
      { eapply frame_weaken; [|eapply frame_trans; [eapply frame_trans; [exact FS|exact (value_frame FB)]|exact (value_frame FO)]].
        unfold union,emptyRegion; intros q [[[Q|Q]|Q]|Q]; auto; contradiction. }
      specialize (N out (Build_ValueFrame FinalFrame (value_rax FO))).
      rewrite !List.length_app in N; cbn [List.length materialize] in N.
      change (Eventually (hostExecutable h) K (State out
        (addrOf h (pos+(List.length (compileE ctx a k)+(1+(List.length (compileE ctx b (k+1))+6))))))) in N.
      change (Eventually (hostExecutable h) K (State out
        (addrOf h (Datatypes.S (pos+List.length (compileE ctx a k))+List.length (compileE ctx b (k+1))+6)))).
      replace (Datatypes.S (pos+List.length (compileE ctx a k))+List.length (compileE ctx b (k+1))+6)%nat
        with (pos+(List.length (compileE ctx a k)+(1+(List.length (compileE ctx b (k+1))+6))))%nat by lia.
      exact N.
Qed.
Print Assumptions compileE_scalar_correct.
End AguaLScalar.

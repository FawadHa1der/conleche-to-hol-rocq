(** Concrete high-half multiplication and the optimized generator's filtered
    register allocation. All undefined product flags are universally covered. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64CompilerBin X64RegFrame AguaL AguaLCompileExpr AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64CompilerBin X64RegFrame AguaLCompileExpr AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenMulhi.
Definition productResult d dst src sf zf af pf :=
  let z:=U (regs d RAX)*U (regs d src) in
  setReg (setFlags (setReg (setReg d RAX (W z)) RDX (W (Z.shiftr z 64)))
    (Flags (negb (Z.eqb (U (W z)) z)) pf af zf sf (negb (Z.eqb (U (W z)) z)))) dst (W (Z.shiftr z 64)).
Lemma product_frame d dst src sf zf af pf :
  RegValue (allowed dst [RAX;RDX]) d (productResult d dst src sf zf af pf) dst
    (evalBin BMulHi (regs d RAX) (regs d src)).
Proof.
  constructor; [constructor|]; unfold productResult; cbn [regs dmem zmms setReg setFlags]; try reflexivity.
  - intros r Free; unfold allowed in Free; cbn [In] in Free.
    repeat rewrite putReg_other by (intro E; apply Free; subst r; auto); reflexivity.
  - rewrite putReg_same; apply mulhi_shift.
Qed.
Theorem mulhi_to_correct dst src d :
  Triple [Instruction (Mul (Reg src));movRR dst RDX] (fun t=>t=d)
    (fun t=>RegValue (allowed dst [RAX;RDX]) d t dst (evalBin BMulHi (regs d RAX) (regs d src))).
Proof.
  intros p h k t K Code Same N; subst t; eapply ev_instruction; [eapply segment_instruction; exact Code|].
  cbn [interp]; rewrite readReg64; cbn [undefinedProduct All]; intros sf zf af pf.
  eapply ev_movRR; [eapply segment_instruction; exact (segment_tail Code)|].
  cbn [machine regs setReg setFlags]; rewrite putReg_same.
  change (Eventually (hostExecutable h) K (State (productResult d dst src sf zf af pf) (addrOf h (Datatypes.S (Datatypes.S k))))).
  replace (Datatypes.S (Datatypes.S k)) with (k+2)%nat by lia; apply N,product_frame.
Qed.
Lemma regEq_true a b : regEq a b=true <-> a=b.
Proof. unfold regEq; destruct (reg_eq_dec a b); intuition discriminate. Qed.
Lemma regEq_false a b : regEq a b=false <-> a<>b.
Proof. unfold regEq; destruct (reg_eq_dec a b); intuition discriminate. Qed.
Lemma containsReg_spec r rs : containsReg r rs=true <-> In r rs.
Proof.
  unfold containsReg; rewrite existsb_exists; split.
  - intros [q [Q E]]; apply regEq_true in E; subst q; exact Q.
  - intro H; exists r; split; [exact H|apply regEq_true; reflexivity].
Qed.
Lemma filtered_distinct (r : reg) rs f : NoDup rs -> (forall q,f q=true -> q<>r) -> NoDup (r::filter f rs).
Proof.
  intros ND Different; constructor; [|apply NoDup_filter,ND].
  intro H; apply filter_In in H; destruct H as [_ H]; apply (Different r H); reflexivity.
Qed.
Theorem genMulhi_correct c w l a b : Correct c w l a -> Correct c w l b ->
  forall dst fr d va vb code,
  AguaL.evalE a l=AguaL.Ok va -> AguaL.evalE b l=AguaL.Ok vb ->
  genMulhi (gen c a) (gen c b) dst fr=Some code ->
  Pre c w l d (AguaL.Binary BMulHi a b) dst fr ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst (evalBin BMulHi va vb)).
Proof.
  intros IHA IHB dst fr d va vb code EA EB Code P.
  destruct (pre_source P) as [FA FB]; destruct (pre_registers P) as [SA SB].
  unfold genMulhi in Code.
  destruct ((regEq dst RAX || containsReg RAX fr) && containsReg RDX fr) eqn:Room; [|discriminate].
  apply andb_true_iff in Room; destruct Room as [Ax Dx]; apply orb_true_iff in Ax; apply containsReg_spec in Dx.
  assert (HasAx : allowed dst fr RAX).
  { unfold allowed; destruct Ax as [Ax|Ax].
    - apply regEq_true in Ax; left; exact Ax.
    - right; apply containsReg_spec,Ax. }
  assert (HasDx : allowed dst fr RDX) by (unfold allowed; right; exact Dx).
  destruct (filter (fun r=>negb (regEq r RAX) && negb (regEq r RDX)) (dst::fr)) as [|tmp rest] eqn:Choice; [discriminate|].
  assert (Tmp : In tmp (dst::fr) /\ tmp<>RAX /\ tmp<>RDX).
  { assert (H : In tmp (filter (fun r=>negb (regEq r RAX) && negb (regEq r RDX)) (dst::fr))) by (rewrite Choice; now left).
    apply filter_In in H; destruct H as [H T]; apply andb_true_iff in T; destruct T as [A B].
    apply negb_true_iff,regEq_false in A; apply negb_true_iff,regEq_false in B; auto. }
  set (af:=filter (fun r=>negb (regEq r RAX)) (dst::fr)) in *.
  set (bf:=filter (fun r=>negb (regEq r RAX) && negb (regEq r tmp)) (dst::fr)) in *.
  destruct (gen c a RAX af) as [ca|] eqn:GA; [|discriminate].
  destruct (gen c b tmp bf) as [cb|] eqn:GB; [|discriminate].
  cbn [obind option_map] in Code; inversion Code; subst code.
  assert (SubA : forall r,allowed RAX af r -> allowed dst fr r).
  { unfold allowed; intros r [E|H]; [subst; exact HasAx|unfold af in H; apply filter_In in H; tauto]. }
  assert (SubB : forall r,allowed tmp bf r -> allowed dst fr r).
  { unfold allowed; intros r [E|H]; [subst; exact (proj1 Tmp)|unfold bf in H; apply filter_In in H; tauto]. }
  assert (NDA : NoDup (RAX::af)).
  { apply filtered_distinct; [exact (pre_distinct P)|]; intros r H; apply negb_true_iff,regEq_false in H; exact H. }
  assert (NDB : NoDup (tmp::bf)).
  { apply filtered_distinct; [exact (pre_distinct P)|]; intros r H; apply andb_true_iff in H.
    destruct H as [_ H]; apply negb_true_iff,regEq_false in H; exact H. }
  assert (PA : Pre c w l d a RAX af).
  { eapply pre_child; [exact P|exact NDA|exact SubA|exact FA|exact SA|apply rf_refl]. }
  pose proof (IHA RAX af d va ca GA EA PA) as A.
  eapply triple_bind; [exact A|]; intros da VA.
  assert (RootA : RegFrame (allowed dst fr) d da) by (eapply rf_weaken; [exact SubA|exact (rv_frame VA)]).
  assert (PB : Pre c w l da b tmp bf).
  { eapply pre_child; [exact P|exact NDB|exact SubB|exact FB|exact SB|exact RootA]. }
  pose proof (IHB tmp bf da vb cb GB EB PB) as B.
  eapply triple_bind; [exact B|]; intros db VB.
  assert (NotAx : ~allowed tmp bf RAX).
  { unfold allowed; intros [E|H]; [destruct Tmp as [_ [T _]]; auto|].
    unfold bf in H; apply filter_In in H; destruct H as [_ H]; apply andb_true_iff in H.
    destruct H as [H _]; apply negb_true_iff,regEq_false in H; apply H; reflexivity. }
  assert (AxValue : regs db RAX=va) by (rewrite (rf_regs (rv_frame VB) RAX NotAx); exact (rv_value VA)).
  eapply triple_weaken; [intros t E; exact E| |apply mulhi_to_correct].
  intros out V; constructor.
  - eapply frame_continue; [eapply frame_continue; [exact RootA|exact (rv_frame VB)|exact SubB]|exact (rv_frame V)|].
    unfold allowed; intros r [E|[E|[E|H]]]; [subst; now left|subst; exact HasAx|subst; exact HasDx|contradiction].
  - rewrite <-AxValue,<-(rv_value VB); exact (rv_value V).
Qed.
Print Assumptions genMulhi_correct.
End AguaLGenMulhi.

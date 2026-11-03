(** Exact tier/index scheduling: cached tier, simple tier loaded after the
    index, and recursive tier evaluation with a protected stack spill. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Memory X64MemoryOwnership
  X64Layout X64Hoare X64Ownership X64Frames AguaL AguaLCompilerLeaf AguaLOperands
  AguaLCompilerCompose AguaLLeafObservation AguaLTemps AguaLCompileExpr
  AguaLArithmetic AguaLTier AguaLExprFacts AguaLExprContract AguaLExprBinary.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Memory X64MemoryOwnership
  X64Layout X64Hoare X64Ownership X64Frames AguaLCompilerLeaf AguaLOperands
  AguaLCompilerCompose AguaLLeafObservation AguaLTemps AguaLCompileExpr
  AguaLArithmetic AguaLTier AguaLExprFacts AguaLExprContract AguaLExprBinary.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLTierIndex.
Definition tierTemps t i := if isSimple t then tempsE i else Nat.max (tempsE t) (1+tempsE i).
Definition tierReg ctx t := if isT ctx t then RSI else RDX.
Definition tierPrefix ctx t i k :=
  if isT ctx t then compileE ctx i k
  else (match loadInto (leafContext ctx) RDX t with
    | Some ld=>compileE ctx i k++ld
    | None=>compileE ctx t k++[movMR (tmp ctx k) RAX]++compileE ctx i (k+1)++[movRM RDX (tmp ctx k)] end)++tierDesc RDX.
Lemma isT_simple ctx t : isT ctx t=true -> isSimple t=true.
Proof. destruct t; cbn [isT isSimple]; intro H; try discriminate; reflexivity. Qed.
Lemma loadInto_simple ctx r t code : loadInto ctx r t=Some code -> isSimple t=true.
Proof. destruct t; cbn [loadInto simpleOp isSimple]; intro H; try discriminate; reflexivity. Qed.
Lemma loadInto_complex ctx r t : loadInto ctx r t=None -> isSimple t=false.
Proof. destruct t; cbn [loadInto simpleOp isSimple]; intro H; try discriminate; reflexivity. Qed.
Theorem tier_index_correct ctx w l e t i k budget d u j :
  Correct ctx w l t -> Correct ctx w l i ->
  AguaL.evalE t l=AguaL.Ok u -> AguaL.evalE i l=AguaL.Ok j ->
  Pre ctx w l d e k budget -> tempsE e=tierTemps t i ->
  Facts ctx w l d t -> Facts ctx w l d i ->
  Safe ctx w l d t (footprint ctx d e k) -> Safe ctx w l d i (footprint ctx d e k) ->
  Layouts ctx t -> Layouts ctx i ->
  Triple (tierPrefix ctx t i k) (fun x=>x=d)
    (fun x=>Frame (footprint ctx d e k) d x /\ regs x RAX=j /\ regs x (tierReg ctx t)=tierBit u).
Proof.
  intros IHT IHI ET EI P Temp FT FI ST SI LT LI.
  unfold tierPrefix,tierReg; destruct (isT ctx t) eqn:Cached.
  - pose proof (@isT_simple ctx t Cached) as Simple.
    unfold tierTemps in Temp; rewrite Simple in Temp.
    assert (PI : Pre ctx w l d i k budget).
    { eapply pre_initial_child; [exact P|lia|rewrite Temp; lia|exact FI|exact SI|exact LI]. }
    pose proof (IHI k budget d j EI PI) as A.
    eapply triple_weaken; [intros x H; exact H| |exact A].
    intros x V; split; [unfold footprint; rewrite Temp; exact (value_frame V)|].
    split; [exact (value_rax V)|].
    eapply cachedTier_use; [eapply cachedTier_frame; [exact (pre_cached P)|exact (value_frame V)]|exact Cached|exact ET].
  - destruct (loadInto (leafContext ctx) RDX t) as [ld|] eqn:Load.
    + pose proof (@loadInto_simple (leafContext ctx) RDX t ld Load) as Simple.
      unfold tierTemps in Temp; rewrite Simple in Temp.
      assert (PI : Pre ctx w l d i k budget).
      { eapply pre_initial_child; [exact P|lia|rewrite Temp; lia|exact FI|exact SI|exact LI]. }
      pose proof (IHI k budget d j EI PI) as A.
      intros p h pos x K Code Same N; subst x; rewrite <-app_assoc in Code.
      eapply A; [eapply segment_app_left; exact Code|reflexivity|].
      intros di VI.
      assert (Froot : Frame (footprint ctx d e k) d di).
      { unfold footprint; rewrite Temp; exact (value_frame VI). }
      assert (ReadyT : Ready (leafContext ctx) t di u).
      { eapply facts_simple; [eapply facts_frame; [exact FT|exact ST|exact Froot]|exact Simple|exact ET]. }
      pose proof (@segment_app_right p pos (compileE ctx i k) _ Code) as Tail.
      eapply loadInto_ready_correct; [exact Load|exact ReadyT|eapply segment_app_left; exact Tail|reflexivity|].
      intros dl E; subst dl.
      eapply tierDesc_precise; [unfold scratch; auto|eapply segment_app_right; exact Tail|reflexivity|].
      intros out [FM [Mask Other]].
      assert (Post : Frame (footprint ctx d e k) d out /\ regs out RAX=j /\ regs out RDX=tierBit u).
      { split.
        - eapply frame_empty_right; [exact Froot|]. eapply frame_empty_right;
            [apply (@frame_setReg emptyRegion di RDX u); unfold scratch; auto|exact FM].
        - split.
          + rewrite Other by discriminate; cbn [regs setReg]; rewrite putReg_other by discriminate; exact (value_rax VI).
          + rewrite Mask; cbn [regs setReg]; rewrite putReg_same; reflexivity. }
      specialize (N out Post); rewrite !List.length_app in N; cbn [tierDesc List.length] in *.
      replace (pos+List.length (compileE ctx i k)+List.length ld+1)%nat with
        (pos+(List.length (compileE ctx i k)+List.length ld+1))%nat by lia; exact N.
    + pose proof (@loadInto_complex (leafContext ctx) RDX t Load) as Complex.
      unfold tierTemps in Temp; rewrite Complex in Temp.
      set (Fa:=tempRegion (regs d RSP) (localCount ctx) k (tempsE t)).
      set (Fb:=tempRegion (regs d RSP) (localCount ctx) (k+1) (tempsE i)).
      set (Froot:=footprint ctx d e k).
      set (sa:=tmpAddr (regs d RSP) (localCount ctx) k).
      assert (Left : forall q,Fa q -> Froot q).
      { unfold Froot,footprint; rewrite Temp; apply temp_mono; [lia|]. pose proof (Nat.le_max_l (tempsE t) (1+tempsE i)); lia. }
      assert (Right : forall q,Fb q -> Froot q).
      { unfold Froot,footprint; rewrite Temp; apply temp_mono; [lia|]. pose proof (Nat.le_max_r (tempsE t) (1+tempsE i)); lia. }
      assert (Spill : forall q,region sa 8 q -> Froot q).
      { intros q Q; apply temp_one in Q. unfold Froot,footprint; rewrite Temp. eapply temp_mono; [| |exact Q]; lia. }
      assert (PT : Pre ctx w l d t k budget).
      { eapply pre_initial_child; [exact P|lia|rewrite Temp; pose proof (Nat.le_max_l (tempsE t) (1+tempsE i)); lia|exact FT|exact ST|exact LT]. }
      pose proof (IHT k budget d u ET PT) as A.
      pose proof (@triple_keeps _ _ _ d eq_refl A) as AK.
      intros p h pos x K Code Same N; subst x; rewrite <-!app_assoc in Code.
      eapply AK; [eapply segment_app_left; exact Code|reflexivity|].
      intros dt [VT KeepT].
      assert (AddrT : addr dt (slot RSP (tmpOff (localCount ctx) k))=sa).
      { rewrite (slot_rsp_frame _ (value_frame VT)),tmpAddr_slot; reflexivity. }
      assert (Owned : exists old,load 8 (dmem dt) (addr dt (slot RSP (tmpOff (localCount ctx) k)))=Some old).
      { rewrite AddrT; eapply reserves_keeps; [exact (pre_reserve P)|exact KeepT|].
        pose proof (pre_bound P) as Bound; rewrite Temp in Bound; lia. }
      pose proof (@segment_app_right p pos (compileE ctx t k) _ Code) as Tail.
      cbn [List.app] in Tail; destruct Owned as [old O].
      eapply ev_movMR; [eapply segment_instruction; exact Tail|exact O|].
      change (Eventually (hostExecutable h) K
        (State (saved dt (tmpOff (localCount ctx) k)) (addrOf h (Datatypes.S (pos+List.length (compileE ctx t k)))))).
      set (ds:=saved dt (tmpOff (localCount ctx) k)).
      assert (FS : Frame (union Fa (region sa 8)) d ds).
      { eapply frame_trans; [exact (value_frame VT)|]. unfold ds,saved; rewrite AddrT; apply frame_store. }
      assert (RootS : Frame Froot d ds).
      { eapply frame_weaken; [|exact FS]; unfold union; intros q [Q|Q]; [apply Left,Q|apply Spill,Q]. }
      assert (KeepS : Keeps d ds) by (eapply keeps_trans; [exact KeepT|apply store_ownership]).
      assert (SP : regs ds RSP=regs d RSP) by (exact (frame_rsp FS)).
      assert (PI : Pre ctx w l ds i (k+1) budget).
      { eapply pre_child; [exact P|lia|rewrite Temp; pose proof (Nat.le_max_r (tempsE t) (1+tempsE i)); lia|exact FI|exact SI|exact LI|exact RootS|exact KeepS]. }
      pose proof (IHI (k+1)%nat budget ds j EI PI) as B.
      unfold footprint in B; rewrite SP in B; fold Fb in B.
      pose proof (segment_tail Tail) as Body.
      eapply B; [eapply segment_app_left; exact Body|reflexivity|].
      intros di VI.
      assert (AddrI : addr di (slot RSP (tmpOff (localCount ctx) k))=sa).
      { rewrite (slot_rsp_frame _ (value_frame VI)); exact AddrT. }
      assert (Saved : load 8 (dmem di) (addr di (slot RSP (tmpOff (localCount ctx) k)))=Some (U u)).
      { rewrite AddrI; rewrite (@frame_load Fb ds di sa 8 (value_frame VI)).
        - unfold ds,saved; cbn [dmem setMem]; rewrite <-AddrT,load_store_word,(value_rax VT); reflexivity.
        - unfold Fb,sa; apply temp_spill_disjoint. pose proof (pre_fit P) as Fit; pose proof (pre_bound P) as Bound.
          rewrite Temp in Bound; repeat rewrite Nat2Z.inj_add in *; lia. }
      pose proof (@segment_app_right p _ (compileE ctx i (k+1)) _ Body) as Reload.
      cbn [List.app] in Reload.
      eapply ev_movRM; [eapply segment_instruction; exact Reload|exact Saved|].
      rewrite W_U.
      eapply tierDesc_precise; [unfold scratch; auto|exact (segment_tail Reload)|reflexivity|].
      intros out [FM [Mask Other]].
      assert (Final : Frame Froot d out).
      { eapply frame_weaken; [|eapply frame_trans; [exact RootS|eapply frame_trans;
          [exact (value_frame VI)|eapply frame_trans;
          [apply (@frame_setReg emptyRegion di RDX u); unfold scratch; auto|exact FM]]]].
        unfold union,emptyRegion; intros q [Q|[Q|[Q|Q]]]; [exact Q|apply Right,Q|contradiction|contradiction]. }
      assert (Post : Frame Froot d out /\ regs out RAX=j /\ regs out RDX=tierBit u).
      { split; [exact Final|]; split.
        - rewrite Other by discriminate; cbn [regs setReg]; rewrite putReg_other by discriminate; exact (value_rax VI).
        - rewrite Mask; cbn [regs setReg]; rewrite putReg_same; reflexivity. }
      specialize (N out Post); rewrite !List.length_app in N; cbn [tierDesc List.length] in N|-*.
      replace (Datatypes.S (Datatypes.S (pos+List.length (compileE ctx t k))+List.length (compileE ctx i (k+1)))+1)%nat
        with (pos+(List.length (compileE ctx t k)+(1+(List.length (compileE ctx i (k+1))+1))+1))%nat by lia.
      exact N.
Qed.
Print Assumptions tier_index_correct.
End AguaLTierIndex.

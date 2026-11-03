(** Actual tier-bit masking, cached-tier register and adjacent descriptor
    addressing. Layout equations are explicit facts about the table offsets,
    not execution or checker-correctness assumptions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaL AguaLCompilerLeaf AguaLCompilerCompose AguaLCompileExpr AguaLHeapView.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaLCompilerLeaf AguaLCompilerCompose AguaLCompileExpr AguaLHeapView.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLTier.
Definition tierBit w := W (Z.land (U w) 1).
Lemma mask1 w : Z.land (U w) 1=U w mod 2.
Proof. change (Z.land (U w) (Z.ones 1)=U w mod 2); rewrite Z.land_ones by lia; reflexivity. Qed.
Lemma tierBit_unsigned w : U (tierBit w)=U w mod 2.
Proof.
  unfold tierBit; rewrite U_W,mask1,Z.mod_small; [reflexivity|].
  pose proof (Z.mod_pos_bound (U w) 2 ltac:(lia)); unfold wordModulus; lia.
Qed.
Lemma tierBit_choice a w : U (tierBit w)=if AguaL.hi (AguaL.tierA a w) then 1 else 0.
Proof.
  rewrite tierBit_unsigned; unfold AguaL.tierA; cbn [AguaL.hi]; rewrite mask1.
  pose proof (Z.mod_pos_bound (U w) 2 ltac:(lia)) as R.
  destruct (U w mod 2 =? 0) eqn:E; cbn [negb]; [apply Z.eqb_eq in E|apply Z.eqb_neq in E]; lia.
Qed.
Theorem tierDesc_correct r d : scratch r ->
  Triple (tierDesc r) (fun t=>t=d)
    (fun t=>Frame emptyRegion d t /\ regs t r=tierBit (regs d r)).
Proof.
  intros Scratch p h k s K C E N; subst s; unfold tierDesc in C.
  eapply ev_instruction; [eapply segment_instruction; exact C|].
  cbn [interp]; rewrite readReg64; cbn [readOp All]; intro af; rewrite writeReg64.
  change (Eventually (hostExecutable h) K
    (State (setReg (setFlags d (fromResult (tierBit (regs d r)) false af false)) r (tierBit (regs d r)))
      (addrOf h (Datatypes.S k)))).
  replace (Datatypes.S k) with (k+1)%nat by lia. apply N; split.
  - constructor; cbn [regs dmem zmms setReg setFlags]; try reflexivity.
    intros q Q; apply putReg_other; intro E; subst; contradiction.
  - apply putReg_same.
Qed.
Theorem tierDesc_precise r d : scratch r ->
  Triple (tierDesc r) (fun t=>t=d)
    (fun t=>Frame emptyRegion d t /\ regs t r=tierBit (regs d r) /\
      forall q,q<>r -> regs t q=regs d q).
Proof.
  intros Scratch p h k s K C E N; subst s; unfold tierDesc in C.
  eapply ev_instruction; [eapply segment_instruction; exact C|].
  cbn [interp]; rewrite readReg64; cbn [readOp All]; intro af; rewrite writeReg64.
  replace (Datatypes.S k) with (k+1)%nat by lia. apply N; split.
  - constructor; cbn [regs dmem zmms setReg setFlags]; try reflexivity.
    intros q Q; apply putReg_other; intro E; subst; contradiction.
  - split; [apply putReg_same|]. intros q Q; apply putReg_other,Q.
Qed.
Record TierLayout ctx a : Prop := {
  tierLengthAdjacent : wordsLength ctx (AguaL.Tiered a true)=wordsLength ctx (AguaL.tier0 a)+8;
  tierBaseAdjacent : wordsBase ctx (AguaL.Tiered a true)=wordsBase ctx (AguaL.tier0 a)+8;
  tierHalfAdjacent : halvesLength ctx (AguaL.Tiered a true)=halvesLength ctx (AguaL.tier0 a)+8
}.
Lemma tier_offset (f : AguaL.tiered -> Z) a w : f (AguaL.Tiered a true)=f (AguaL.tier0 a)+8 ->
  f (AguaL.tierA a w)=f (AguaL.tier0 a)+8*U (tierBit w).
Proof.
  intro Adj; rewrite (@tierBit_choice a w).
  unfold AguaL.tierA; cbn [AguaL.hi]; destruct (negb (Z.land (U w) 1 =? 0));
    [rewrite Adj|]; unfold AguaL.tier0; ring.
Qed.
Lemma tdesc_address d r off w : regs d r=tierBit w ->
  addr d (tdesc r off)=descriptor d (off+8*U (tierBit w)).
Proof.
  intro R; unfold descriptor,tdesc,slot,addr; cbn [base index displacement scaleZ].
  apply (f_equal W). pose proof (f_equal U R) as UR; lia.
Qed.
Theorem tdesc_word_length ctx a d r w : TierLayout ctx a -> regs d r=tierBit w ->
  addr d (tdesc r (wordsLength ctx (AguaL.tier0 a)))=descriptor d (wordsLength ctx (AguaL.tierA a w)).
Proof.
  intros L R; rewrite (@tdesc_address d r (wordsLength ctx (AguaL.tier0 a)) w R).
  rewrite (@tier_offset (wordsLength ctx) a w (tierLengthAdjacent L)); reflexivity.
Qed.
Theorem tdesc_word_base ctx a d r w : TierLayout ctx a -> regs d r=tierBit w ->
  addr d (tdesc r (wordsBase ctx (AguaL.tier0 a)))=descriptor d (wordsBase ctx (AguaL.tierA a w)).
Proof.
  intros L R; rewrite (@tdesc_address d r (wordsBase ctx (AguaL.tier0 a)) w R).
  rewrite (@tier_offset (wordsBase ctx) a w (tierBaseAdjacent L)); reflexivity.
Qed.
Theorem tdesc_half_length ctx a d r w : TierLayout ctx a -> regs d r=tierBit w ->
  addr d (tdesc r (halvesLength ctx (AguaL.tier0 a)))=descriptor d (halvesLength ctx (AguaL.tierA a w)).
Proof.
  intros L R; rewrite (@tdesc_address d r (halvesLength ctx (AguaL.tier0 a)) w R).
  rewrite (@tier_offset (halvesLength ctx) a w (tierHalfAdjacent L)); reflexivity.
Qed.
Definition CachedTier ctx l d := forall x,tierLocal ctx=Some x -> regs d RSI=tierBit (AguaL.locals l x).
Theorem cachedTier_use ctx l d t v : CachedTier ctx l d -> isT ctx t=true ->
  AguaL.evalE t l=AguaL.Ok v -> regs d RSI=tierBit v.
Proof.
  intros C T V; destruct t; cbn [isT] in T; try discriminate.
  destruct (tierLocal ctx) as [x|] eqn:X; [|discriminate]. apply Nat.eqb_eq in T; subst x.
  cbn [AguaL.evalE] in V; inversion V; subst v; apply C,X.
Qed.
Theorem cachedTier_frame ctx l d t A : CachedTier ctx l d -> Frame A d t -> CachedTier ctx l t.
Proof.
  intros C F x X; rewrite (frame_regs F); [apply C,X|unfold scratch; intuition discriminate].
Qed.
Print Assumptions tierDesc_correct.
Print Assumptions tdesc_word_base.
End AguaLTier.

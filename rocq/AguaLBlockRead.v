(** The actual eight-byte source read compileE suffix. It checks len>=8 and
    index<=len-8 before reading eight consecutive bytes; no unsigned wrap can
    bypass either bound. Both array and ROM sources are covered. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaL AguaLCompilerLeaf AguaLCompilerCompose AguaLCompilerCmp AguaLCompilerBool
  AguaLArrayMemory AguaLHeapView AguaLRomRead AguaLCompileExpr.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaLCompilerLeaf AguaLCompilerCompose AguaLCompilerCmp AguaLCompilerBool
  AguaLArrayMemory AguaLHeapView AguaLRomRead AguaLCompileExpr.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBlockRead.
Definition byteBlockCode ctx s := [srcLen ctx RDX s;
  Instruction (Cmp (Reg RDX) (Imm 8));jcc CB "ca_error";
  Instruction (Bin Sub (Reg RDX) (Imm 8));Instruction (Cmp (Reg RAX) (RM (Reg RDX)));jcc CA "ca_error";
  srcBase ctx s;movRM RAX (Addr RCX (Some (RAX,Sc1)) 0)].
Definition remaining n := sub (W n) (W 8).
Definition minCompared d n := setFlags (setReg d RDX (W n)) (subFlags (W n) (W 8) (remaining n)).
Definition lengthSub d n := setReg (setFlags (minCompared d n) (subFlags (W n) (W 8) (remaining n))) RDX (remaining n).
Definition rangeCompared d n := setFlags (lengthSub d n)
  (subFlags (regs d RAX) (remaining n) (sub (regs d RAX) (remaining n))).
Definition blockResult ctx w d s n value := setReg
  (setReg (rangeCompared d n) RCX (sourceBaseWord ctx w d s)) RAX value.
Lemma remaining_unsigned n : 8<=n<wordModulus -> U (remaining n)=n-8.
Proof.
  intro B; unfold remaining; rewrite sub_unsigned,(U_W n).
  change ((n mod wordModulus-8) mod wordModulus=n-8).
  rewrite (Z.mod_small n wordModulus) by lia; rewrite Z.mod_small by lia; reflexivity.
Qed.
Lemma min_check_false d n : 8<=n<wordModulus -> test CB (status (minCompared d n))=false.
Proof.
  intro B; change (test CB (subFlags (W n) (W 8) (sub (W n) (W 8)))=false).
  rewrite cmp_unsigned_below,(U_W n); change ((n mod wordModulus<?8)=false).
  rewrite Z.mod_small by lia; apply Z.ltb_ge; lia.
Qed.
Lemma range_check_false d n : 8<=n<wordModulus -> U (regs d RAX)+8<=n ->
  test CA (status (rangeCompared d n))=false.
Proof.
  intros N I; change (test (negCC (cmpCC AguaL.Ule))
    (subFlags (regs d RAX) (remaining n) (sub (regs d RAX) (remaining n)))=false).
  rewrite test_negCC,cmpCC_correct; cbn [AguaL.evalCmp]; rewrite remaining_unsigned by exact N.
  apply Bool.negb_false_iff,Z.leb_le; lia.
Qed.
Lemma range_frame d n : Frame emptyRegion d (rangeCompared d n).
Proof.
  constructor; unfold rangeCompared,lengthSub,minCompared; cbn [regs dmem zmms setFlags setReg]; try reflexivity.
  intros r H; unfold scratch in H; repeat rewrite putReg_other by tauto; reflexivity.
Qed.
Lemma range_rax d n : regs (rangeCompared d n) RAX=regs d RAX.
Proof.
  unfold rangeCompared,lengthSub,minCompared; cbn [regs setFlags setReg];
    repeat rewrite putReg_other by discriminate; reflexivity.
Qed.
Lemma block_address ctx w d s n :
  addr (setReg (rangeCompared d n) RCX (sourceBaseWord ctx w d s)) (Addr RCX (Some (RAX,Sc1)) 0)=
  W (U (sourceBaseWord ctx w d s)+U (regs d RAX)).
Proof.
  unfold addr; cbn [base index displacement scaleZ regs setReg].
  rewrite putReg_same,putReg_other,range_rax by discriminate; f_equal; ring.
Qed.
Local Opaque W U sub subFlags.
Lemma ev_min_compare e Q d n pc next : fetch e pc=Some (Cmp (Reg RDX) (Imm 8),next) ->
  Eventually e Q (State (minCompared d n) next) ->
  Eventually e Q (State (setReg d RDX (W n)) pc).
Proof. intros F K; eapply ev_cmpRI; [exact F|exact K]. Qed.
Lemma ev_length_sub e Q d n pc next : fetch e pc=Some (Bin Sub (Reg RDX) (Imm 8),next) ->
  Eventually e Q (State (lengthSub d n) next) ->
  Eventually e Q (State (minCompared d n) pc).
Proof. intros F K; eapply ev_subRI; [exact F|exact K]. Qed.
Lemma ev_range_compare e Q d n pc next : fetch e pc=Some (Cmp (Reg RAX) (RM (Reg RDX)),next) ->
  Eventually e Q (State (rangeCompared d n) next) ->
  Eventually e Q (State (lengthSub d n) pc).
Proof. intros F K; eapply ev_cmpRR; [exact F|exact K]. Qed.
Lemma ev_min_branch e Q d n pc next label : fetch e pc=Some (JumpIf CB label,next) ->
  8<=n<wordModulus -> Eventually e Q (State (minCompared d n) next) ->
  Eventually e Q (State (minCompared d n) pc).
Proof.
  intros F B K; eapply ev_branch; [exact F|]. cbn [machine]; rewrite min_check_false by exact B; exact K.
Qed.
Lemma ev_range_branch e Q d n pc next label : fetch e pc=Some (JumpIf CA label,next) ->
  8<=n<wordModulus -> U (regs d RAX)+8<=n -> Eventually e Q (State (rangeCompared d n) next) ->
  Eventually e Q (State (rangeCompared d n) pc).
Proof.
  intros F B I K; eapply ev_branch; [exact F|]. cbn [machine]; rewrite range_check_false by assumption; exact K.
Qed.
Lemma ld8x8_success m s i value : AguaL.ld8x8 m s i=AguaL.Ok value ->
  U i+8<=Z.of_nat (List.length (AguaL.src8 m s)) /\
  W (AguaL.leBytes (firstn 8 (AguaL.skipZ (AguaL.src8 m s) (U i))))=value.
Proof.
  unfold AguaL.ld8x8; destruct (U i+8<=?Z.of_nat (List.length (AguaL.src8 m s))) eqn:B; [|discriminate].
  intro E; injection E as E; split; [apply Z.leb_le,B|exact E].
Qed.
Definition boundsCode ctx s := [srcLen ctx RDX s;
  Instruction (Cmp (Reg RDX) (Imm 8));jcc CB "ca_error";
  Instruction (Bin Sub (Reg RDX) (Imm 8));Instruction (Cmp (Reg RAX) (RM (Reg RDX)));jcc CA "ca_error"].
Theorem byte_bounds_correct p (h : Host p) k ctx w l d s Q :
  SourceFacts ctx w l d s -> U (regs d RAX)+8<=sourceLength l s ->
  Segment p k (boundsCode ctx s) ->
  (forall t,Frame emptyRegion d t -> regs t RAX=regs d RAX ->
    Eventually (hostExecutable h) Q (State t (addrOf h (k+6)))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros Facts Bound Code N; destruct (@source_parts ctx w l d s Facts) as [Fit Data].
  assert (Len : 8<=sourceLength l s<wordModulus) by (pose proof (U_range (regs d RAX)); lia).
  unfold boundsCode in Code.
  eapply srcLen_correct; [exact Facts|eapply segment_app_left; exact Code|reflexivity|].
  intros t E; subst t; cbn [List.length]; replace (k+1)%nat with (Datatypes.S k) by lia.
  eapply ev_min_compare; [eapply segment_instruction; exact (segment_tail Code)|].
  eapply ev_min_branch; [eapply segment_instruction; exact (segment_tail (segment_tail Code))|exact Len|].
  eapply ev_length_sub; [eapply segment_instruction; exact (segment_tail (segment_tail (segment_tail Code)))|].
  eapply ev_range_compare; [eapply segment_instruction; exact (segment_tail (segment_tail (segment_tail (segment_tail Code))))|].
  eapply ev_range_branch; [eapply segment_instruction; exact (segment_tail (segment_tail (segment_tail (segment_tail (segment_tail Code)))))|exact Len|exact Bound|].
  replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))))) with (k+6)%nat by lia.
  apply N; [apply range_frame|apply range_rax].
Qed.
Theorem byte_block_refines p (h : Host p) k ctx w l d s value Q :
  SourceFacts ctx w l d s -> AguaL.ld8x8 (AguaL.heap l) s (regs d RAX)=AguaL.Ok value ->
  Segment p k (byteBlockCode ctx s) ->
  (forall t,ValueFrame emptyRegion d t value ->
    Eventually (hostExecutable h) Q (State t (addrOf h (k+8)))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros Facts Eval Code N.
  destruct (@ld8x8_success (AguaL.heap l) s (regs d RAX) value Eval) as [Bound Value].
  change (Segment p k (boundsCode ctx s++[srcBase ctx s;movRM RAX (Addr RCX (Some (RAX,Sc1)) 0)])) in Code.
  eapply byte_bounds_correct; [exact Facts|exact Bound|eapply segment_app_left; exact Code|].
  intros t F Index.
  assert (FT : SourceFacts ctx w l t s) by (eapply sourceFacts_empty_frame; eauto).
  destruct (@source_parts ctx w l t s FT) as [Fit Data].
  pose proof (@segment_app_right p k (boundsCode ctx s) _ Code) as Tail.
  change (Segment p (k+6) [srcBase ctx s;movRM RAX (Addr RCX (Some (RAX,Sc1)) 0)]) in Tail.
  eapply srcBase_correct; [exact FT|eapply segment_app_left; exact Tail|reflexivity|].
  intros u E; subst u; cbn [List.length].
  replace (k+6+1)%nat with (Datatypes.S (k+6)) by lia.
  eapply ev_movRM with (v:=AguaL.leBytes (firstn 8 (AguaL.skipZ (AguaL.src8 (AguaL.heap l) s) (U (regs t RAX))))).
  - eapply segment_instruction; exact (segment_tail Tail).
  - cbn [machine dmem setReg]; unfold addr; cbn [base index displacement scaleZ regs setReg].
    rewrite putReg_same,putReg_other by discriminate.
    replace (U (sourceBaseWord ctx w t s)+0+1*U (regs t RAX)) with
      (U (sourceBaseWord ctx w t s)+U (regs t RAX)) by ring.
    apply byte_block_read; [exact Data|rewrite Index; exact Bound].
  - cbn [machine]. rewrite Index,Value.
    replace (Datatypes.S (Datatypes.S (k+6))) with (k+8)%nat by lia.
    apply N; constructor; [|apply putReg_same].
    eapply frame_weaken; [|eapply frame_trans; [exact F|eapply frame_trans;
      [apply (@frame_setReg emptyRegion t RCX (sourceBaseWord ctx w t s)); unfold scratch; auto|
       apply (@frame_setReg emptyRegion (setReg t RCX (sourceBaseWord ctx w t s)) RAX value); unfold scratch; auto]]].
    unfold union,emptyRegion; tauto.
Qed.
Lemma blockResult_frame ctx w d s n value : ValueFrame emptyRegion d (blockResult ctx w d s n value) value.
Proof.
  constructor; [constructor|]; unfold blockResult,rangeCompared,lengthSub,minCompared;
    cbn [regs dmem zmms setReg setFlags]; try reflexivity.
  intros r H; unfold scratch in H; repeat rewrite putReg_other by tauto; reflexivity.
Qed.
Print Assumptions byte_block_refines.
End AguaLBlockRead.

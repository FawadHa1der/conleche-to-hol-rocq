(** Every successful execution of the complete staged L interpreter preserves
    the actual forward-analysis facts, array sizes, and unwritten locals.
    Structural induction handles all17 statements; fuel induction handles
    recursive calls and subsequent loop iterations. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBce AguaLBceFacts AguaLBceConnect AguaLBceOperations
  AguaLBceLoads AguaLBceConditions AguaLBceState AguaLBceKill AguaLBcePostContract.
Import ListNotations X64Words AguaLBce AguaLBceFacts AguaLBceConnect AguaLBceOperations
  AguaLBceLoads AguaLBceConditions AguaLBceState AguaLBceKill AguaLBcePostContract.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBcePost.
Theorem fsound_step p k : FSound k -> FSound (AguaL.step p k).
Proof.
  intros K s; induction s as [|x e|a i e|a i e|s IHs t IHt|c s IHs t IHt|c s IHs|
    |es|xs f args|e|g e|a t i e|d di a si n|d di a si n|x a i e classes|a t i e];
    intros l fa r l' Run H; cbn [AguaL.step] in Run.
  - inversion Run; subst r l'; eapply post_same; [exact H|reflexivity|apply sizes_refl|reflexivity].
  - destruct (bind_ok Run) as [v [E Ret]]; inversion Ret; subst r l'; constructor.
    + apply sizes_heap; reflexivity.
    + intros y Out; apply setLoc_out; intro Eq; apply Out; left; symmetry; exact Eq.
    + intros _; apply holds_setFact; assumption.
    + discriminate.
  - destruct (bind_ok Run) as [j [I Rest]]; destruct (bind_ok Rest) as [v [E Ret]].
    unfold AguaL.bound in Ret; destruct (U j <? Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a))) eqn:Bound; [|discriminate].
    inversion Ret; subst r l'; eapply post_store; [reflexivity|apply sizes_set8|reflexivity|].
    apply holds_addLt.
    + apply holds_addLoads; [exact H|apply loads_append; [eapply loads_sound,I|eapply loads_sound,E]].
    + intros _ _ v' V; rewrite I in V; inversion V; subst v'; apply Z.ltb_lt,Bound.
  - destruct (bind_ok Run) as [j [I Rest]]; destruct (bind_ok Rest) as [v [E Ret]].
    unfold AguaL.bound in Ret; destruct (U j <? Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))) eqn:Bound; [|discriminate].
    inversion Ret; subst r l'; eapply post_store; [reflexivity|apply sizes_set64|reflexivity|].
    apply holds_addLt.
    + apply holds_addLoads; [exact H|apply loads_append; [eapply loads_sound,I|eapply loads_sound,E]].
    + intros _ _ v' V; rewrite I in V; inversion V; subst v'; apply Z.ltb_lt,Bound.
  - destruct (bind_ok Run) as [[sig mid] [First Rest]].
    pose proof (IHs l fa sig mid First H) as P1; destruct sig.
    + pose proof (post_facts P1 eq_refl) as Facts.
      destruct (postF (Some fa) s) as [fb|] eqn:Post; [|contradiction].
      pose proof (IHt mid fb r l' Rest Facts) as P2; constructor.
      * eapply sizes_trans; [exact (post_sizes P1)|exact (post_sizes P2)].
      * intros y Out; rewrite (post_locals P2 y), (post_locals P1 y); [reflexivity|eapply outside_left,Out|eapply outside_right,Out].
      * intro Normal; cbn [postF]; rewrite Post; exact (post_facts P2 Normal).
      * intro Break; cbn [hasBrk]; rewrite (post_break P2 Break); apply orb_true_r.
    + inversion Rest; subst r l'; constructor.
      * exact (post_sizes P1).
      * intros y Out; apply (post_locals P1 y); eapply outside_left,Out.
      * discriminate.
      * intros _; cbn [hasBrk]; rewrite (post_break P1 eq_refl); reflexivity.
    + inversion Rest; subst r l'; constructor.
      * exact (post_sizes P1).
      * intros y Out; apply (post_locals P1 y); eapply outside_left,Out.
      * discriminate.
      * discriminate.
  - destruct (bind_ok Run) as [b [C Branch]]; destruct b.
    + pose proof (IHs l (condAll fa c true) r l' Branch (@holds_condAll fa l c true H C)) as P; constructor.
      * exact (post_sizes P).
      * intros y Out; apply (post_locals P y); eapply outside_left,Out.
      * intro Normal; apply holds_join; left; exact (post_facts P Normal).
      * intro Break; cbn [hasBrk]; rewrite (post_break P Break); reflexivity.
    + pose proof (IHt l (condAll fa c false) r l' Branch (@holds_condAll fa l c false H C)) as P; constructor.
      * exact (post_sizes P).
      * intros y Out; apply (post_locals P y); eapply outside_right,Out.
      * intro Normal; apply holds_join; right; exact (post_facts P Normal).
      * intro Break; cbn [hasBrk]; rewrite (post_break P Break); apply orb_true_r.
  - assert (Head : Holds (killAll fa (writes s)) l).
    { eapply holds_killAll; [exact H|reflexivity|apply sizes_refl]. }
    destruct (bind_ok Run) as [b [C Branch]]; destruct b.
    + destruct (bind_ok Branch) as [[sig mid] [Body Next]].
      pose proof (IHs l (condAll fa c true) sig mid Body (@holds_condAll fa l c true H C)) as P1.
      assert (HeadNext : Holds (killAll fa (writes s)) mid).
      { eapply holds_killAll; [exact H|exact (post_locals P1)|exact (post_sizes P1)]. }
      destruct sig.
      * pose proof (K (AguaL.While c s) mid (killAll fa (writes s)) r l' Next HeadNext) as P2; constructor.
        -- eapply sizes_trans; [exact (post_sizes P1)|exact (post_sizes P2)].
        -- intros y Out; rewrite (post_locals P2 y Out),(post_locals P1 y Out); reflexivity.
        -- intro Normal; pose proof (post_facts P2 Normal) as Post; cbn [postF] in Post|-*; rewrite killAll_idem in Post; exact Post.
        -- exact (post_break P2).
      * inversion Next; subst r l'; constructor.
        -- exact (post_sizes P1).
        -- exact (post_locals P1).
        -- intros _; cbn [postF]; rewrite (post_break P1 eq_refl); exact HeadNext.
        -- discriminate.
      * inversion Next; subst r l'; constructor.
        -- exact (post_sizes P1).
        -- exact (post_locals P1).
        -- discriminate.
        -- discriminate.
    + inversion Branch; subst r l'; constructor.
      * apply sizes_refl.
      * reflexivity.
      * intros _; cbn [postF]; destruct (hasBrk s); [exact Head|eapply holds_condAll; eauto].
      * discriminate.
  - inversion Run; subst r l'; constructor; [apply sizes_refl|reflexivity|discriminate|reflexivity].
  - destruct (bind_ok Run) as [vs [Args Ret]]; inversion Ret; subst r l'; constructor;
      [apply sizes_refl|reflexivity|discriminate|discriminate].
  - destruct (bind_ok Run) as [vs [Args Rest]]; destruct (bind_ok Rest) as [[rs mid] [Call Ret]].
    inversion Ret; subst r l'; destruct (@invoke_sizes p k f vs rs l mid K Call) as [Loc Sizes].
    assert (Sizes' : SameSizes l (AguaL.setLocs mid xs rs)).
    { eapply sizes_trans; [exact Sizes|apply sizes_heap; apply setLocs_heap]. }
    assert (Loc' : forall y,~In y xs -> AguaL.locals (AguaL.setLocs mid xs rs) y=AguaL.locals l y).
    { intros y Out; rewrite setLocs_out; [apply Loc|exact Out]. }
    constructor; [exact Sizes'|exact Loc'| |discriminate].
    intros _; apply holds_killAll with (l:=l); [apply holds_addLoads; [exact H|eapply argsLoads_sound,Args]|exact Loc'|exact Sizes'].
  - destruct (bind_ok Run) as [v [E Impossible]]; discriminate.
  - destruct (bind_ok Run) as [v [E Ret]]; inversion Ret; subst r l'.
    eapply post_store; [reflexivity|apply sizes_setGlobal|reflexivity|apply holds_addLoads; [exact H|eapply loads_sound,E]].
  - destruct (bind_ok Run) as [u [T R1]]; destruct (bind_ok R1) as [j [I R2]]; destruct (bind_ok R2) as [v [E Ret]].
    unfold AguaL.bound in Ret; destruct (U j <? Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))) eqn:Bound; [|discriminate].
    inversion Ret; subst r l'; eapply post_store; [reflexivity|apply sizes_set64|reflexivity|].
    assert (Loads : Holds (addLoads fa (loads t++loads i++loads e)) l).
    { apply holds_addLoads; [exact H|apply loads_append; [eapply loads_sound,T|apply loads_append; [eapply loads_sound,I|eapply loads_sound,E]]]. }
    destruct (keyT a t) as [key|] eqn:Key; [|exact Loads]; apply holds_addLt; [exact Loads|].
    intros _ _ v' V; rewrite I in V; inversion V; subst v'; rewrite (@keyT_length a t key l u Key T); apply Z.ltb_lt,Bound.
  - destruct (bind_ok Run) as [da [D R1]]; destruct (bind_ok R1) as [vi [I R2]];
      destruct (bind_ok R2) as [sa [A R3]]; destruct (bind_ok R3) as [vj [J R4]]; destruct (bind_ok R4) as [v [N Ret]].
    destruct (AguaL.blockBound vi v _ && AguaL.blockBound vj v _) eqn:Bound; [|discriminate].
    inversion Ret; subst r l'; eapply post_same; [exact H|reflexivity|apply size_copy64|reflexivity].
  - destruct (bind_ok Run) as [da [D R1]]; destruct (bind_ok R1) as [vi [I R2]];
      destruct (bind_ok R2) as [vj [J R3]]; destruct (bind_ok R3) as [v [N Ret]].
    destruct (AguaL.blockBound vi v _ && AguaL.blockBound vj v _) eqn:Bound; [|discriminate].
    inversion Ret; subst r l'; eapply post_same; [exact H|reflexivity|apply size_copy8w|reflexivity].
  - destruct (bind_ok Run) as [vi [I R1]]; destruct (bind_ok R1) as [ve [E Ret]].
    destruct ((U vi <=? U ve) && (U ve <=? Z.of_nat (List.length (AguaL.src8 (AguaL.heap l) a)))) eqn:Bound; [|discriminate].
    inversion Ret; subst r l'; constructor.
    + apply sizes_heap; reflexivity.
    + intros y Out; apply setLoc_out; intro Eq; apply Out; left; symmetry; exact Eq.
    + intros _; apply holds_kill with (l:=l); [exact H|apply setLoc_out|apply sizes_heap; reflexivity].
    + discriminate.
  - destruct (bind_ok Run) as [u [T R1]]; destruct (bind_ok R1) as [j [I R2]]; destruct (bind_ok R2) as [v [E Ret]].
    destruct (U j/2 <? Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))) eqn:Bound; [|discriminate].
    inversion Ret; subst r l'; eapply post_store; [reflexivity|apply sizes_set32|reflexivity|].
    assert (Loads : Holds (addLoads fa (loads t++loads i++loads e)) l).
    { apply holds_addLoads; [exact H|apply loads_append; [eapply loads_sound,T|apply loads_append; [eapply loads_sound,I|eapply loads_sound,E]]]. }
    destruct (key32 a t) as [key|] eqn:Key; [|exact Loads]; apply holds_addLt; [exact Loads|].
    intros _ _ v' V; rewrite I in V; inversion V; subst v'; rewrite (@key32_length a t key l u Key T).
    apply Z.ltb_lt in Bound; pose proof (Z.div_mod (U j) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (U j) 2 ltac:(lia)); lia.
Qed.
Theorem fsound_exec p fuel : FSound (AguaL.exec p fuel).
Proof.
  induction fuel; [intros s l fa r l' Run; discriminate|apply fsound_step; exact IHfuel].
Qed.
Theorem fsound_stepExec p fuel : FSound (AguaL.step p (AguaL.exec p fuel)).
Proof. apply fsound_step,fsound_exec. Qed.
Theorem fholds_head fa l s : FHolds fa l -> FHolds (headF fa s) l.
Proof. destruct fa; [|contradiction]; intro H; eapply holds_killAll; [exact H|reflexivity|apply sizes_refl]. Qed.
Theorem fholds_head_after run fa s l l' r : FSound run -> FHolds (headF fa s) l ->
  run s l=AguaL.Ok (r,l') -> FHolds (headF fa s) l'.
Proof.
  destruct fa; [|contradiction]; intros Sound H Run; pose proof (Sound s l _ r l' Run H) as P.
  cbn [headF option_map FHolds] in H|-*; rewrite <-killAll_idem.
  eapply holds_killAll; [exact H|exact (post_locals P)|exact (post_sizes P)].
Qed.
Print Assumptions fsound_exec.
Print Assumptions fholds_head_after.
End AguaLBcePost.

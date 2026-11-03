(** Accepted-run invariants for generated recursors. These facts extract
    actual checker runs and generator equations; they do not assume a
    semantic recursor kit or accept exported right-hand sides as proofs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck.
Import ListNotations.
Unset Implicit Arguments.
Module BlockRecursorFacts.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck.
Module B := InductiveBlocks.

Definition ConstantChecked ops env cv :=
  Env_find env (cv_name cv) = None /\
  Name_mem (cv_name cv) reservedBasisNames = false /\
  Name_nodup (cv_lparams cv) = true /\
  looseBVarsBounded 0 (cv_type cv) = true /\ hasFvar (cv_type cv) = false /\
  allLevelParamsDefined (cv_lparams cv) (cv_type cv) = true /\
  constsResolve env (cv_type cv) = true /\
  exists st u, opInfer ops env 0 (cv_type cv) = ret st /\ opEnsureSort ops env 0 st = ret u.

Theorem classConstOk_checked : forall ops env cv,
  classConstOk ops env cv = ret tt -> ConstantChecked ops env cv.
Proof.
  intros ops env cv h; unfold classConstOk in h.
  apply bind_ok in h as [[] [h1 h]]; apply bind_ok in h as [[] [h2 h]].
  apply bind_ok in h as [[] [h3 h]]; apply bind_ok in h as [[] [h4 h]].
  apply bind_ok in h as [[] [h5 h]]; apply bind_ok in h as [[] [h6 h]].
  apply bind_ok in h as [[] [h7 h]]; apply bind_ok in h as [st [hi h]].
  apply bind_ok in h as [u [hs h]].
  apply guard_ok in h1 as [h1 _]; apply guard_ok in h2 as [h2 _].
  apply guard_ok in h3 as [h3 _]; apply guard_ok in h4 as [h4 _].
  apply guard_ok in h5 as [h5 _]; apply guard_ok in h6 as [h6 _].
  apply guard_ok in h7 as [h7 _].
  apply negb_true_iff in h1,h2,h5.
  unfold ConstantChecked. destruct (Env_find env (cv_name cv)); [discriminate|].
  repeat split; auto. exists st,u; auto.
Qed.

Definition RecTypeGenerated ops env g k rc incoming c generated :=
  B.rs_tgt rc = match majorMember (nth c (genClasses g) defaultMajor) with Some t => t | None => k end /\
  B.rs_rP rc = genNumParams g+length (genSlots g) /\
  B.rs_mI rc = B.rs_rP rc+majorNumIndices (nth c (genClasses g) defaultMajor) /\
  cv_name generated = cv_name (B.rs_cvR rc) /\
  cv_lparams generated = cv_lparams (B.rs_cvR rc) /\
  classGenRecTy g c = Some (cv_type generated) /\
  ConstantChecked ops env generated /\
  opDefEq ops env 0 (cv_type incoming) (cv_type generated) = ret true.

Theorem classRecTyOk_generated : forall ops env g k rc incoming c generated,
  classRecTyOk ops env g k rc incoming c = ret generated ->
  RecTypeGenerated ops env g k rc incoming c generated.
Proof.
  intros ops env g k rc incoming c generated h; unfold classRecTyOk in h.
  apply bind_ok in h as [[] [ht h]]; apply bind_ok in h as [[] [hp h]].
  apply bind_ok in h as [ty [hg h]]; apply bind_ok in h as [[] [hc h]].
  apply bind_ok in h as [ok [he h]]; apply bind_ok in h as [[] [ho h]].
  apply guard_ok in ht as [ht _]; apply Nat.eqb_eq in ht.
  apply guard_ok in hp as [hp _]; apply andb_true_iff in hp as [hr hm].
  apply Nat.eqb_eq in hr,hm. apply unwrap_ok in hg.
  apply guard_ok in ho as [ho _]; subst ok.
  inversion h; subst generated. apply classConstOk_checked in hc.
  unfold RecTypeGenerated; simpl; repeat (first [assumption | reflexivity | split]).
Qed.

Theorem classRecTysOk_checked : forall ops env g k rcs cvs cs gens,
  classRecTysOk ops env g k rcs cvs cs = ret gens ->
  length gens = length rcs /\ length rcs <= length cvs /\ length rcs <= length cs /\
  Forall (ConstantChecked ops env) gens.
Proof.
  intros ops env g k rcs; induction rcs as [|rc rcs IH]; intros cvs cs gens h.
  - simpl in h; inversion h; subst; simpl; repeat split; [lia|lia|constructor].
  - destruct cvs as [|cv cvs]; [discriminate|].
    destruct cs as [|c cs]; [discriminate|].
    simpl in h; apply bind_ok in h as [gen [hg h]].
    apply bind_ok in h as [rest [hr h]]; inversion h; subst gens.
    destruct (IH cvs cs rest hr) as [hl [hv [hc hs]]].
    apply classRecTyOk_generated in hg; unfold RecTypeGenerated in hg.
    destruct hg as [_ [_ [_ [_ [_ [_ [hgen _]]]]]]].
    simpl; repeat split; try lia; constructor; assumption.
Qed.

Definition RuleChecked ops envT envR cv n rhs :=
  looseBVarsBounded 0 rhs = true /\ hasFvar rhs = false /\
  allLevelParamsDefined (cv_lparams cv) rhs = true /\
  constsResolve envR rhs = true /\
  (exists ty, opInfer ops envR 0 rhs = ret ty) /\
  exists doms body, stripLams n rhs = Some (doms,body) /\
    forallb (constsResolve envT) doms = true.

Theorem classRuleOk_checked : forall ops envT envR cv n rhs out,
  classRuleOk ops envT envR cv n rhs = ret out ->
  out = rhs /\ RuleChecked ops envT envR cv n rhs.
Proof.
  intros ops envT envR cv n rhs out h; unfold classRuleOk in h.
  apply bind_ok in h as [[] [h1 h]]; apply bind_ok in h as [[] [h2 h]].
  apply bind_ok in h as [[] [h3 h]]; apply bind_ok in h as [ty [hi h]].
  apply bind_ok in h as [[doms body] [hl h]]; apply bind_ok in h as [[] [hd h]].
  apply guard_ok in h1 as [h1 _]; apply andb_true_iff in h1 as [hb hf]; apply negb_true_iff in hf.
  apply guard_ok in h2 as [hu _]; apply guard_ok in h3 as [hr _].
  apply guard_ok in hd as [hd _]; apply unwrap_ok in hl.
  inversion h; subst out. split; [reflexivity|].
  unfold RuleChecked; repeat split; auto.
  - exists ty; exact hi.
  - exists doms,body; auto.
Qed.

Definition ConstructorRuleGenerated ops envT envR g recOf cv c ctor rhs :=
  classGenRule g recOf (map LParam (cv_lparams cv)) c ctor = Some rhs /\
  RuleChecked ops envT envR cv (genNumParams g+length (genSlots g)+ctorNumFields ctor) rhs.

Theorem classRulesOk_generated : forall ops envT envR g recOf cv c ctors rhss,
  classRulesOk ops envT envR g recOf cv c ctors = ret rhss ->
  Forall2 (ConstructorRuleGenerated ops envT envR g recOf cv c) ctors rhss.
Proof.
  intros ops envT envR g recOf cv c ctors; induction ctors as [|ctor ctors IH]; intros rhss h; simpl in h.
  - inversion h; constructor.
  - apply bind_ok in h as [gen [hg h]]; apply bind_ok in h as [r [hr h]].
    apply bind_ok in h as [rs [hrs h]]; inversion h; subst rhss.
    apply unwrap_ok in hg. apply classRuleOk_checked in hr as [he hc]; subst r.
    constructor; [split; assumption|apply IH; exact hrs].
Qed.

Lemma Forall2_length : forall A D (P : A -> D -> Prop) xs ys,
  Forall2 P xs ys -> length xs = length ys.
Proof. intros A D P xs ys h; induction h; simpl; congruence. Qed.
Lemma Forall2_nth_error : forall A D (P : A -> D -> Prop) xs ys,
  Forall2 P xs ys -> forall i x, nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ P x y.
Proof.
  intros A D P xs ys h; induction h; intros [|i] z hz; simpl in *; try discriminate.
  - inversion hz; subst; eauto.
  - apply IHh; exact hz.
Qed.

Theorem classRulesOk_indexed : forall ops envT envR g recOf cv c ctors rhss i ctor,
  classRulesOk ops envT envR g recOf cv c ctors = ret rhss ->
  nth_error ctors i = Some ctor ->
  exists rhs, nth_error rhss i = Some rhs /\
    ConstructorRuleGenerated ops envT envR g recOf cv c ctor rhs.
Proof.
  intros. eapply Forall2_nth_error; [eapply classRulesOk_generated; eassumption|eassumption].
Qed.

Definition EntryGenerated ops envT envR g recOf (entry : ConstantVal*(TargetMajor*list Expr)) :=
  exists c, fst (snd entry) = nth c (genClasses g) defaultMajor /\
    Forall2 (ConstructorRuleGenerated ops envT envR g recOf (fst entry) c)
      (nth c (genCtors g) []) (snd (snd entry)).

Theorem classRecsRulesOk_generated : forall ops envT envR g recOf cvs cs out,
  classRecsRulesOk ops envT envR g recOf cvs cs = ret out ->
  Forall (EntryGenerated ops envT envR g recOf) out /\
  map fst out = firstn (length cs) cvs.
Proof.
  intros ops envT envR g recOf cvs; induction cvs as [|cv cvs IH]; intros [|c cs] out h; simpl in h.
  - inversion h; subst; split; constructor.
  - inversion h; subst; split; constructor.
  - inversion h; subst; split; constructor.
  - apply bind_ok in h as [rhss [hr h]]; apply bind_ok in h as [rest [ht h]].
    inversion h; subst out; destruct (IH cs rest ht) as [hv he].
    split; [constructor|simpl; f_equal; exact he].
    + exists c; split; [reflexivity|eapply classRulesOk_generated; exact hr].
    + exact hv.
Qed.

(** The final generated output contains rules for independently generated
    constructor branches; this follows from acceptance of the whole stage. *)
Theorem genRecCheck_generated : forall ops env p nested params tbl rd ms cvs block out,
  genRecCheck ops env p nested params tbl rd ms cvs block = ret out ->
  exists g envR gens,
    envR = classFeR p (genClasses g) gens (readClasses rd) env /\
    classRecTysOk ops env g (B.blockK p) (B.bs_recs p)
      (map B.rs_cvR (B.bs_recs p)) (readClasses rd) = ret gens /\
    Forall (EntryGenerated ops env envR g (classRecOf (readClasses rd) gens)) out /\
    map fst out = firstn (length (readClasses rd)) gens.
Proof.
  intros ops env p nested params tbl rd ms cvs block out h; unfold genRecCheck in h.
  apply bind_ok in h as [[] [hp h]]; apply bind_ok in h as [stream [hs h]].
  assert (hs' : stream = map B.rs_cvR (B.bs_recs p)).
  { clear h hp. remember (B.bs_recs p) as recs; clear Heqrecs.
    revert stream hs; induction recs as [|r recs IH]; intros stream hs; simpl in hs.
    - inversion hs; reflexivity.
    - apply bind_ok in hs as [[] [hr hs]]; apply bind_ok in hs as [rest [ht hs]].
      inversion hs; subst; simpl; f_equal; apply IH; exact ht. }
  subst stream.
  apply bind_ok in h as [[] [hk h]]; apply bind_ok in h as [[] [he h]].
  apply bind_ok in h as [majors [hm h]]; apply bind_ok in h as [ctors [hc h]].
  apply bind_ok in h as [[] [hn h]]; apply bind_ok in h as [tys [ht h]].
  apply bind_ok in h as [pre [hpre h]]; apply bind_ok in h as [gens [hgens h]].
  apply classRecsRulesOk_generated in h as [hv hvnames].
  eexists; eexists; exists gens; repeat split; eauto.
Qed.

(** The source recursor-type loop processes every declared recursor. Its
    successful run prevents the final zip-shaped loop from truncating. *)
Theorem genRecCheck_complete : forall ops env p nested params tbl rd ms cvs block out,
  genRecCheck ops env p nested params tbl rd ms cvs block = ret out ->
  length out = length (B.bs_recs p) /\
  Forall (fun entry => ConstantChecked ops env (fst entry)) out /\
  exists g envR gens,
    envR = classFeR p (genClasses g) gens (readClasses rd) env /\
    map fst out = gens /\
    Forall (EntryGenerated ops env envR g (classRecOf (readClasses rd) gens)) out.
Proof.
  intros ops env p nested params tbl rd ms cvs block out h.
  destruct (genRecCheck_generated ops env p nested params tbl rd ms cvs block out h)
    as [g [envR [gens [he [ht [hv hn]]]]]].
  destruct (classRecTysOk_checked ops env g (B.blockK p) (B.bs_recs p)
    (map B.rs_cvR (B.bs_recs p)) (readClasses rd) gens ht) as [hl [_ [hc hchecked]]].
  rewrite firstn_all2 in hn by lia.
  split; [rewrite <- hl,<- hn,length_map; reflexivity|].
  split.
  - rewrite <- hn in hchecked. rewrite Forall_forall in hchecked |- *.
    intros entry hin; apply hchecked; apply in_map; exact hin.
  - exists g,envR,gens; auto.
Qed.

(** Rule packaging preserves branch order, constructor identity and each
    generated body. Nested rules change only their explicit firing metadata. *)
Theorem sumRules_indexed : forall find np cs rhss i cv nf rhs,
  nth_error cs i = Some (cv,nf) -> nth_error rhss i = Some rhs ->
  nth_error (sumRules find np cs rhss) i = Some
    (mkRecRule (cv_name cv) nf np FirePlain rhs
      (recRuleKOf find (cv_name cv)) (recRuleEtaOf find (cv_name cv))).
Proof.
  intros find np cs; induction cs as [|[cv0 nf0] cs IH]; intros [|rhs0 rhss] [|i] cv nf rhs hc hr;
    simpl in *; try discriminate.
  - inversion hc; inversion hr; subst; reflexivity.
  - eapply IH; eauto.
Qed.

Theorem tgtStoredRules_indexed : forall find cv rp m rhss i ctor nf rhs,
  nth_error (majorCtors m) i = Some (ctor,nf) -> nth_error rhss i = Some rhs ->
  exists rule, nth_error (tgtStoredRules find cv rp m rhss) i = Some rule /\
    rr_ctor rule = cv_name ctor /\ rr_nfields rule = nf /\
    rr_ctorParams rule = majorNumParams m /\ rr_rhs rule = rhs /\
    rr_fire rule = match majorMember m with Some _ => FirePlain | None => auxRuleFire m rp end.
Proof.
  intros find cv rp m rhss i ctor nf rhs hc hr.
  pose proof (sumRules_indexed find (majorNumParams m) (majorCtors m) rhss i ctor nf rhs hc hr) as hs.
  unfold tgtStoredRules; destruct (majorMember m) as [member|].
  - eexists; split; [exact hs|repeat split; reflexivity].
  - rewrite nth_error_map,hs; simpl. eexists; split; [reflexivity|repeat split; reflexivity].
Qed.
End BlockRecursorFacts.
Print Assumptions BlockRecursorFacts.genRecCheck_generated.
Print Assumptions BlockRecursorFacts.genRecCheck_complete.
Print Assumptions BlockRecursorFacts.tgtStoredRules_indexed.

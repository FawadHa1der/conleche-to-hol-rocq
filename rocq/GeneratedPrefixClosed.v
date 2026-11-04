(** Scope of the actual generated prefix from syntactic source closure and
    its executed recursor-type check. The checker supplies the no-free-variable
    guard; source signatures supply bound-variable closure before abstraction.
    Both conditions matter because closing may capture a pre-existing bvar. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockRecursorFacts
  OpenSyntaxFacts OpenTyping FlatPosMono U4Slots FlatConstructorInstall RestoredCtorReading GeneratedSlotList
  GeneratedMinorReading GeneratedMotiveReading GeneratedMinorScopes.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedPrefixClosed.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts FlatPositivityMono.
Definition Closed e:=bvarBound e=0.
Lemma abstract_bound:forall e i k,bvarBound e<=k->bvarBound(abstract1 e i k)<=S k.
Proof.
  induction e;intros i k he;cbn[bvarBound abstract1]in *;try lia.
  - destruct(n=?i);cbn[bvarBound];lia.
  - specialize(IHe1 i k);specialize(IHe2 i k);lia.
  - specialize(IHe1 i k);specialize(IHe2 i(S k));lia.
  - specialize(IHe1 i k);specialize(IHe2 i(S k));lia.
  - specialize(IHe1 i k);specialize(IHe2 i k);specialize(IHe3 i(S k));lia.
  - apply IHe;exact he.
Qed.
Lemma telescope_closed:forall fs dep body,Forall Closed fs->Closed body->Closed(closeTelescope fs dep body).
Proof.
  induction fs;intros dep body hf hb;[exact hb|].
  inversion hf as[|? ? ha ht];subst;unfold Closed in *;cbn[closeTelescope bvarBound].
  pose proof(abstract_bound(closeTelescope fs(S dep)body)dep 0 ltac:(pose proof(IHfs(S dep)body ht hb);lia));lia.
Qed.
Lemma instantiate_closed:forall e a,bvarBound e<=1->Closed a->Closed(instantiate1 e a 0).
Proof. intros e a he ha;pose proof(bvarBound_instantiate1 e a 0 ha he);unfold Closed;lia. Qed.
Lemma open_closed:forall n e dep fvs body,openPisAtFvars n e dep=Some(fvs,body)->Closed e->
  Forall Closed(map fvarTypeD fvs) /\ Forall Closed fvs /\ Closed body.
Proof.
  induction n;intros e dep fvs body ho hc;cbn[openPisAtFvars]in ho.
  - inversion ho;subst;repeat split;constructor||exact hc.
  - destruct e;try discriminate;unfold Closed in hc;cbn[bvarBound]in hc.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar dep e1)0)(S dep))as[[vs tail]|]eqn:hr;try discriminate;
      cbn[optionBind]in ho;inversion ho;subst fvs body.
    destruct(IHn _ _ _ _ hr(instantiate_closed e2(EFVar dep e1)ltac:(lia)eq_refl))as[hds[hvs ht]].
    split;[constructor;[unfold Closed;cbn[fvarTypeD];lia|exact hds]|split;[constructor;[reflexivity|exact hvs]|exact ht]].
Qed.
Lemma instPis_closed:forall args e tail,instPisWith args e=Some tail->Forall Closed args->Closed e->Closed tail.
Proof.
  induction args;intros e tail hr ha he;[inversion hr;subst;exact he|].
  destruct e;try discriminate;inversion ha as[|? ? hhead hrest];subst.
  apply(IHargs _ _ hr hrest);apply instantiate_closed;[unfold Closed in he;cbn[bvarBound]in he;lia|exact hhead].
Qed.
Lemma appArgs_closed:forall e,Closed e->Forall Closed(getAppArgs e).
Proof.
  induction e;intro hc;try constructor;unfold Closed in hc;cbn[bvarBound]in hc.
  cbn[getAppArgs];apply Forall_app;split;[apply IHe1;unfold Closed;lia|constructor;[unfold Closed;lia|constructor]].
Qed.
Lemma apps_closed:forall f args,Closed f->Forall Closed args->Closed(mkAppN f args).
Proof. intros f args hf ha;apply RestoredCtorReading.apps_bvar_closed;[exact hf|intros e he;exact(proj1(Forall_forall _ _)ha e he)]. Qed.
Lemma first_closed:forall A(P:A->Prop)xs n,Forall P xs->Forall P(skipn n xs).
Proof. intros A P xs;induction xs;intros[|n]hx;cbn[skipn];try exact hx;try constructor;inversion hx;apply IHxs;assumption. Qed.
Lemma nth_closed:forall xs i d,Forall Closed xs->i<length xs->Closed(nth i xs d).
Proof. intros xs i d hh hi;apply(proj1(Forall_forall _ _)hh);apply nth_In;exact hi. Qed.
Lemma target_closed:forall vs e ws,targetPiDomsWith vs e=Some ws->Forall Closed vs->Closed e->
  length ws=length vs /\ Forall Closed ws.
Proof.
  induction vs;intros e ws hr hv he;cbn[targetPiDomsWith]in hr.
  - inversion hr;subst;split;reflexivity||constructor.
  - destruct e;try discriminate;destruct(targetPiDomsWith vs(instantiate1 e2 a 0))as[ds|]eqn:ht;try discriminate;
      inversion hr;subst ws;inversion hv as[|? ? ha hvs];subst.
    unfold Closed in he;cbn[bvarBound]in he.
    destruct(IHvs _ _ ht hvs(instantiate_closed e2 a ltac:(lia)ha))as[hl hd];split;[cbn[length];lia|constructor;[unfold Closed;lia|exact hd]].
Qed.
Lemma optionMap_closed:forall A(f:A->option Expr)xs ys,optionMapM f xs=Some ys->
  (forall x y,In x xs->f x=Some y->Closed y)->Forall Closed ys.
Proof.
  intros A f xs;induction xs;intros ys hr hc;cbn[optionMapM]in hr.
  - inversion hr;constructor.
  - destruct(f a)as[y|]eqn:hy;try discriminate;cbn[optionBind]in hr;destruct(optionMapM f xs)as[rest|]eqn:ht;try discriminate;
      inversion hr;subst;constructor;[apply(hc a y(or_introl eq_refl)hy)|apply(IHxs rest eq_refl);intros x z hi hz;apply(hc x z(or_intror hi)hz)].
Qed.
Lemma genMajor_closed:forall g c dep fvs major,genMajor g c dep=Some(fvs,major)->
  Closed(nth c(genFormerTys g)defaultExpr)->Forall Closed(majorArgs(nth c(genClasses g)defaultMajor))->
  Forall Closed(map fvarTypeD fvs) /\ Closed major.
Proof.
  intros g c dep fvs major hr ht ha;destruct(GeneratedMotiveReading.genMajor_parts _ _ _ _ _ hr)as[tail[leaf[hs[ho ->]]]].
  destruct(open_closed _ _ _ _ _ ho(instPis_closed _ _ _ hs ha ht))as[hd[hvs hb]].
  split;[exact hd|apply apps_closed;[reflexivity|apply Forall_app;split;assumption]].
Qed.
Lemma motive_closed:forall g c dep ty,motiveTy g c dep=Some ty->
  Closed(nth c(genFormerTys g)defaultExpr)->Forall Closed(majorArgs(nth c(genClasses g)defaultMajor))->Closed ty.
Proof.
  intros g c dep ty hr ht ha;unfold motiveTy in hr;destruct(genMajor g c dep)as[[vs major]|]eqn:hg;try discriminate;
    inversion hr;subst ty;destruct(genMajor_closed _ _ _ _ _ hg ht ha)as[hd hm].
  apply telescope_closed;[exact hd|unfold Closed in *;cbn[bvarBound];lia].
Qed.
Lemma ih_closed:forall g x dep fvs ws l ty,length fvs=ctorNumFields x->length ws=ctorNumFields x->
  Forall Closed fvs->Forall Closed ws->l<length(GeneratedSlotList.rows x)->
  GeneratedMinorReading.ihType g x dep fvs ws l=Some ty->Closed ty.
Proof.
  intros g x dep fvs ws l ty hnf hnw hf hw hl hr.
  assert(hrow:In(nth l(GeneratedSlotList.rows x)(0,(0,0)))(GeneratedSlotList.rows x))by(apply nth_In;exact hl).
  destruct(nth l(GeneratedSlotList.rows x)(0,(0,0)))as[i[c tele]]eqn:he.
  destruct(GeneratedSlotList.rows_member x i c tele hrow)as[hi hk].
  unfold GeneratedMinorReading.ihType in hr;rewrite he in hr;cbn[fst snd]in hr;unfold ihParts in hr;
    destruct(openPisAtFvars tele(nth i ws defaultExpr)(dep+ctorNumFields x+l))as[[vs leaf]|]eqn:ho;try discriminate;
    cbn[optionBind fst snd]in hr;inversion hr;subst ty.
  destruct(open_closed _ _ _ _ _ ho(nth_closed ws i defaultExpr hw ltac:(lia)))as[hd[hvs hb]].
  apply telescope_closed;[exact hd|apply apps_closed;[reflexivity|apply Forall_app;split]].
  - apply first_closed;apply appArgs_closed;exact hb.
  - constructor;[apply apps_closed;[apply nth_closed;[exact hf|lia]|exact hvs]|constructor].
Qed.
Lemma minor_closed:forall g c x dep ty,minorTy g c x dep=Some ty->
  Closed(ctorDeclared x)->Closed(ctorWalked x)->Forall Closed(majorArgs(nth c(genClasses g)defaultMajor))->Closed ty.
Proof.
  intros g c x dep ty hr hd hw ha;destruct(GeneratedMinorReading.minor_parts _ _ _ _ _ hr)as[fvs[res[ws[ihs[ho[ht[hi ->]]]]]]].
  destruct(open_closed _ _ _ _ _ ho hd)as[hds[hvs hb]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ ho))as hn.
  destruct(target_closed _ _ _ ht hvs hw)as[hwn hws].
  apply telescope_closed;[apply Forall_app;split;[exact hds|]|].
  - apply(optionMap_closed _ _ _ _ hi);intros l ih hin hgen;apply in_seq in hin;
      exact(ih_closed g x dep fvs ws l ih hn ltac:(lia)hvs hws ltac:(lia)hgen).
  - unfold GeneratedMinorReading.conclusion;apply apps_closed;[reflexivity|apply Forall_app;split].
    + apply first_closed;apply appArgs_closed;exact hb.
    + constructor;[apply apps_closed;[reflexivity|apply Forall_app;split;assumption]|constructor].
Qed.
Definition SourceClosed g:=
  Forall Closed(map fvarTypeD(genParams g)) /\
  (forall s key,nth_error(genSlots g)s=Some(Motive key)->
    Closed(nth(length(filter(fun t=>isMotive(nth t(genSlots g)defaultSlot))(seq 0 s)))(genFormerTys g)defaultExpr)) /\
  (forall c,Forall Closed(majorArgs(nth c(genClasses g)defaultMajor))) /\
  (forall c x,In x(nth c(genCtors g)[])->Closed(ctorDeclared x) /\ Closed(ctorWalked x)).
Theorem prefix_closed:forall g pre,prefixBinders g=Some pre->SourceClosed g->Forall Closed pre.
Proof.
  intros g pre hr[hp[ht[ha hc]]];unfold prefixBinders in hr;destruct(optionMapM _ _)as[bs|]eqn:hb;try discriminate;
    inversion hr;subst pre;apply Forall_app;split;[exact hp|].
  apply(optionMap_closed _ _ _ _ hb);intros i ty hi hg;destruct(nth i(genSlots g)defaultSlot)as[key|c name ihs]eqn:hs.
  - apply(motive_closed _ _ _ _ hg);[apply(ht i key);rewrite <-hs;apply nth_error_nth';apply in_seq in hi;lia|apply ha].
  - destruct(find _ _)as[x|]eqn:hf;try discriminate;apply find_some in hf as[hx hn].
    destruct(hc c x hx)as[hd hw];exact(minor_closed g c x _ ty hg hd hw(ha c)).
Qed.
Lemma abstract_range_inv:forall e dep k,fvarRange(abstract1 e dep k)<=dep->fvarRange e<=S dep.
Proof.
  induction e;intros dep k he;cbn[abstract1 fvarRange]in *;try lia.
  - destruct(n=?dep)eqn:hn;cbn[fvarRange]in he;[apply Nat.eqb_eq in hn|];lia.
  - specialize(IHe1 dep k);specialize(IHe2 dep k);lia.
  - specialize(IHe1 dep k);specialize(IHe2 dep(S k));lia.
  - specialize(IHe1 dep k);specialize(IHe2 dep(S k));lia.
  - specialize(IHe1 dep k);specialize(IHe2 dep k);specialize(IHe3 dep(S k));lia.
  - apply(IHe dep k);exact he.
Qed.
Lemma telescope_scope:forall fs dep body,Forall Closed fs->fvarRange(closeTelescope fs dep body)<=dep->
  ConstructorU4Slots.FieldsScoped dep fs.
Proof.
  induction fs;intros dep body hc hr;[exact I|].
  inversion hc as[|? ? ha ht];subst;cbn[closeTelescope fvarRange]in hr;split.
  - split;[lia|exact ha].
  - apply(IHfs(S dep)body ht);apply(abstract_range_inv _ dep 0);lia.
Qed.
Lemma scope_prefix:forall fs gs dep,ConstructorU4Slots.FieldsScoped dep(fs++gs)->ConstructorU4Slots.FieldsScoped dep fs.
Proof. induction fs;intros gs dep h;[exact I|destruct h as[ha ht];split;[exact ha|apply(IHfs gs(S dep)ht)]]. Qed.
Lemma telescope_prefix_scope:forall fs gs dep body,Forall Closed fs->
  fvarRange(closeTelescope(fs++gs)dep body)<=dep->ConstructorU4Slots.FieldsScoped dep fs.
Proof.
  induction fs;intros gs dep body hc hr;[exact I|].
  inversion hc as[|? ? ha ht];subst;cbn[List.app closeTelescope fvarRange]in hr;split.
  - split;[lia|exact ha].
  - apply(IHfs gs(S dep)body ht);apply(abstract_range_inv _ dep 0);lia.
Qed.
Theorem checked_prefix_scope:forall ops env g k rc incoming c cv pre,
  prefixBinders g=Some pre->genPrefix g=pre->SourceClosed g->
  classRecTyOk ops env g k rc incoming c=ret cv->ConstructorU4Slots.FieldsScoped 0 pre.
Proof.
  intros ops env g k rc incoming c cv pre hp he hc hr.
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ hr)as[_[_[_[_[_[hg[hchecked _]]]]]]].
  assert(hfree:hasFvar(cv_type cv)=false)by(exact(proj1(proj2(proj2(proj2(proj2 hchecked)))))).
  unfold classGenRecTy in hg;rewrite he in hg;destruct(genMajor g c(length pre))as[[ifs major]|];try discriminate;
    inversion hg as[hty].
  pose proof(FlatConstructorInstallation.hasFvar_range _ hfree)as hzero;rewrite <-hty in hzero.
  apply(telescope_prefix_scope pre(map fvarTypeD ifs++[major])0
    (mkAppN(motVar g c)(ifs++[EFVar(length pre+length ifs)major]))(prefix_closed g pre hp hc));lia.
Qed.
End GeneratedPrefixClosed.
Print Assumptions GeneratedPrefixClosed.checked_prefix_scope.

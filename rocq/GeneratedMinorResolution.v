(** Closed generated IH types only mention names from their walked field
    domains. The minor conclusion's newly installed constructor is kept
    separate. Free-variable annotations are removed by the actual closeN
    operation, so no inverse annotation-resolution premise is introduced. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor OpenTyping
  ReadNameSupport GeneratedSlotList GeneratedMinorReading RestoredTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorResolution.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping RestoredTelescopeReading.
Definition Resolves env e:=ReadNameSupport.resolves env e=true.
Lemma close_same:forall e env d k, ReadNameSupport.resolves env(closeN d k e)=ReadNameSupport.resolves env(readAt 0 e).
Proof. intros;unfold readAt;rewrite !ReadNameSupport.close;reflexivity. Qed.
Lemma read_resolves:forall env e d,Resolves env e->ReadNameSupport.resolves env(readAt d e)=true.
Proof. intros env e d h;unfold readAt;rewrite ReadNameSupport.close;exact h. Qed.
Lemma at_resolves:forall env e d,ReadNameSupport.resolves env(readAt d e)=true->Resolves env e.
Proof. intros env e d h;unfold readAt in h;rewrite ReadNameSupport.close in h;exact h. Qed.
Lemma resolves_pi:forall env a b,Resolves env(EForall a b)<->Resolves env a /\ Resolves env b.
Proof. intros;apply andb_true_iff. Qed.
Lemma resolves_app:forall env a b,Resolves env(EApp a b)<->Resolves env a /\ Resolves env b.
Proof. intros;apply andb_true_iff. Qed.
Lemma instantiate_resolves:forall e env a k,Resolves env e->Resolves env a->Resolves env(instantiate1 e a k).
Proof. intros e env a k he ha;apply ReadNameSupport.instantiate;assumption. Qed.
Lemma abstract_resolves:forall e env i k,Resolves env e->Resolves env(abstract1 e i k).
Proof. intros e env i k he;unfold Resolves;rewrite ReadNameSupport.abstract;exact he. Qed.
Lemma telescope_resolves:forall fs env dep body,Forall(Resolves env)fs->Resolves env body->Resolves env(closeTelescope fs dep body).
Proof.
  induction fs;intros env dep body hfs hb;[exact hb|].
  inversion hfs;subst;apply resolves_pi;split;[assumption|apply abstract_resolves;apply IHfs;assumption].
Qed.
Lemma apps_resolve:forall args env head,Resolves env head->Forall(Resolves env)args->Resolves env(mkAppN head args).
Proof. induction args;intros env head hh ha;[exact hh|inversion ha;subst;cbn[mkAppN];apply IHargs;[apply resolves_app;auto|assumption]]. Qed.
Lemma args_resolve:forall e env,Resolves env e->Forall(Resolves env)(getAppArgs e).
Proof. induction e;intros env he;cbn[getAppArgs];try constructor;apply resolves_app in he as[h1 h2];apply Forall_app;split;[apply IHe1;exact h1|constructor;[exact h2|constructor]]. Qed.
Lemma open_domains:forall n e dep vs leaf,openPisAtFvars n e dep=Some(vs,leaf)->forall env,Resolves env e->
  Forall(Resolves env)(map fvarTypeD vs) /\ Resolves env leaf.
Proof.
  induction n;intros e dep vs leaf ho env he;cbn[openPisAtFvars]in ho.
  - inversion ho;subst;split;[constructor|exact he].
  - destruct e;try discriminate;destruct(openPisAtFvars n(instantiate1 e2(EFVar dep e1)0)(S dep))as[[xs rest]|]eqn:hr;try discriminate.
    inversion ho;subst vs leaf;apply resolves_pi in he as[ha hb].
    destruct(IHn _ _ _ _ hr env(instantiate_resolves e2 env(EFVar dep e1)0 hb eq_refl))as[hs hl].
    split;[cbn[map fvarTypeD];constructor;assumption|exact hl].
Qed.
Lemma openers_resolve:forall vs dep,Openers dep vs->forall env,Forall(Resolves env)vs.
Proof. induction vs;intros dep hv env;[constructor|destruct hv as[[ty ->]hv];constructor;[reflexivity|apply IHvs with(S dep);exact hv]]. Qed.
Lemma walked_domains:forall vs e ws,targetPiDomsWith vs e=Some ws->forall env,
  Forall(Resolves env)vs->Resolves env e->Forall(Resolves env)ws.
Proof.
  induction vs;intros e ws hw env hv he;cbn[targetPiDomsWith]in hw.
  - inversion hw;constructor.
  - destruct e;try discriminate;destruct(targetPiDomsWith vs(instantiate1 e2 a 0))as[fs|]eqn:hfs;try discriminate.
    inversion hw;subst ws;apply resolves_pi in he as[ha hb];inversion hv;subst;constructor;[exact ha|].
    apply(IHvs _ _ hfs env);[assumption|apply instantiate_resolves;assumption].
Qed.
Lemma nth_resolves:forall env xs i,Forall(Resolves env)xs->Resolves env(nth i xs defaultExpr).
Proof. intros env xs;induction xs;intros[|i]h;try reflexivity;inversion h;subst;[assumption|apply IHxs;assumption]. Qed.
Theorem ih_resolves:forall env g x dep fvs ws l ty,
  Forall(Resolves env)fvs->Forall(Resolves env)ws->GeneratedMinorReading.ihType g x dep fvs ws l=Some ty->Resolves env ty.
Proof.
  intros env g x dep fvs ws l ty hfv hws ht;unfold GeneratedMinorReading.ihType in ht.
  destruct(nth l(GeneratedSlotList.rows x)(0,(0,0)))as[i[c tele]];unfold ihParts in ht.
  destruct(openPisAtFvars tele(nth i ws defaultExpr)(dep+ctorNumFields x+l))as[[vs leaf]|]eqn:ho;try discriminate.
  inversion ht;subst ty;cbn[fst snd].
  destruct(open_domains _ _ _ _ _ ho env(nth_resolves env ws i hws))as[hdom hleaf].
  apply telescope_resolves;[exact hdom|];apply apps_resolve;[reflexivity|].
  apply Forall_app;split.
  - pose proof(args_resolve leaf env hleaf)as hargs;rewrite Forall_forall in hargs.
    apply Forall_forall;intros a ha;apply hargs.
    rewrite <-(firstn_skipn(majorNumParams(nth c(genClasses g)defaultMajor))(getAppArgs leaf));apply in_or_app;right;exact ha.
  - constructor;[apply apps_resolve;[apply nth_resolves;exact hfv|apply openers_resolve with(dep+ctorNumFields x+l);eapply openPisAtFvars_openers;exact ho]|constructor].
Qed.
Theorem generated_ih:forall env g x dep fvs res ws l ty,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->Resolves env(ctorWalked x)->
  GeneratedMinorReading.ihType g x dep fvs ws l=Some ty->ReadNameSupport.resolves env(readAt(dep+ctorNumFields x+l)ty)=true.
Proof.
  intros env g x dep fvs res ws l ty ho hw hr ht;apply read_resolves.
  assert(hfv:Forall(Resolves env)fvs)by(apply openers_resolve with dep;eapply openPisAtFvars_openers;exact ho).
  eapply ih_resolves;[exact hfv|exact(walked_domains _ _ _ hw env hfv hr)|exact ht].
Qed.
End GeneratedMinorResolution.
Print Assumptions GeneratedMinorResolution.generated_ih.

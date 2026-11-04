(** Bound-variable closure of class-generator inputs follows from the
    actual class reader and normal-table attachment. External container
    signatures use the existing environment's declaration-scope invariant;
    no generated prefix or generated-type closure is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts GeneratedPrefixClosed ClassCtorFacts ClassMajorFacts ClassFieldBounds ClassReadBounds ClassMotiveOrder
  AcceptedRecursorStages AcceptedFormerDomains FormerCheckFacts FlatConstructorInstall BlockHoleFacts SourceScopes SourceConstants.
Import ListNotations.
Unset Implicit Arguments.
Module ClassInputClosed.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck GeneratedPrefixClosed.
Definition DeclsClosed env:=forall name ci,Env_find env name=Some ci->Closed(cv_type(toConstantVal ci)).
Lemma scoped_declarations:forall env,SourceScopes.Scoped env->DeclsClosed env.
Proof. intros env hh n ci hc;exact(proj2(proj2(proj1(hh n ci hc)))). Qed.
Lemma levels_bound:forall e ks us,bvarBound(instantiateLevels ks us e)=bvarBound e.
Proof. induction e;intros ks us;cbn[instantiateLevels bvarBound];try reflexivity;try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;reflexivity. Qed.
Lemma firstn_closed:forall xs n,Forall Closed xs->Forall Closed(firstn n xs).
Proof. induction xs;intros[|n]hx;cbn[firstn];try solve[constructor];inversion hx;constructor;[assumption|apply IHxs;assumption]. Qed.
Definition CtorClosed(ca:ConstantVal*nat):=Closed(cv_type(fst ca)).
Definition Inputs(cvs:list ConstantVal)m:=Forall Closed(majorArgs m) /\ Forall CtorClosed(majorCtors m) /\
  forall t,majorMember m=Some t->t<length cvs.
Lemma entry_value:forall ind ci entry,nestCtorEntry ind ci=Some entry->toConstantVal ci=fst entry.
Proof.
  intros ind ci entry hr;destruct ci;try discriminate;unfold nestCtorEntry in hr;
    destruct(InductiveBlocks.stripPis _ _)as[[ds body]|];try discriminate;
    destruct(getAppFn body);try discriminate;destruct(Name_eqb _ _);try discriminate;inversion hr;reflexivity.
Qed.
Lemma container_closed:forall env ind np ctors,DeclsClosed env->targetCtorsOf env ind=Some(np,ctors)->Forall CtorClosed ctors.
Proof.
  intros env ind np ctors hd hr;unfold targetCtorsOf,nestContainer in hr;cbn[ctxFind]in hr;
    destruct(Env_find env ind)as[ci|];try discriminate;destruct ci;try discriminate.
  remember(filterMap _ _)as cs eqn:hcs.
  assert(hmap:ctors=map(fun c:ConstantVal*(nat*nat)=>(fst c,snd(snd c)))cs).
  { destruct cs as[|[cv[cp cf]]cs];inversion hr;reflexivity. }
  rewrite hmap;apply Forall_forall;intros ca hca.
  apply in_map_iff in hca as[entry[<- hin]].
  rewrite hcs in hin;apply ClassFieldBounds.filterMap_In in hin as[name[hn he]].
  destruct(Env_find env name)as[ci|]eqn:hfind;try discriminate;cbn[optionBind]in he.
  pose proof(entry_value ind ci entry he)as hv;unfold CtorClosed;cbn[fst];rewrite <-hv;exact(hd name ci hfind).
Qed.
Lemma target_inputs:forall env p ctors params fvs ty m cvs,
  DeclsClosed env->length cvs=InductiveBlocks.blockK p->Forall Closed fvs->
  (forall cs,In cs ctors->Forall CtorClosed cs)->
  targetMajorOf env p ctors params fvs ty=ret m->Inputs cvs m.
Proof.
  intros env p ctors params fvs ty m cvs hd hlen hf hcs hr;pose proof hr as hrun;unfold targetMajorOf in hr;
    destruct(getAppFn ty);try discriminate;destruct(InductiveBlocks.findNameIdx _ _)as[t|]eqn:ht.
  - apply bind_ok in hr as[member[hm hr]];apply bind_ok in hr as[cs[hc hr]];apply bind_ok in hr as[[][hg hr]];
      inversion hr;subst m;apply unwrap_ok in hc.
    split;[apply firstn_closed;exact hf|split;[apply hcs;exact(nth_error_In _ _ hc)|]].
    intros q hq;cbn[majorMember]in hq;inversion hq;subst q;rewrite hlen;
      exact(ClassMajorFacts.target_member_bound _ _ _ _ _ _ _ hrun t eq_refl).
  - apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[[np cs][hc hr]];apply bind_ok in hr as[[][hb hr]];
      apply bind_ok in hr as[[][ho hr]];apply bind_ok in hr as[r[hi hr]];apply bind_ok in hr as[ok[he hr]];
      apply bind_ok in hr as[[][hok hr]];inversion hr;subst m;apply unwrap_ok in hc;apply guard_ok in hb as[hb _];
      apply andb_true_iff in hb as[hlen' hargs];cbn[fst snd]in hargs.
    split.
    + apply Forall_forall;intros a ha;rewrite forallb_forall in hargs;specialize(hargs a ha);apply andb_true_iff in hargs as[hc' _];apply Nat.eqb_eq;exact hc'.
    + split;[exact(container_closed env n np cs hd hc)|intros q hq;discriminate].
Qed.
Lemma majors_inputs:forall ops env p ctors params keys ms cvs,
  DeclsClosed env->length cvs=InductiveBlocks.blockK p->Forall Closed params->
  (forall cs,In cs ctors->Forall CtorClosed cs)->
  classMajors ops env p ctors params keys=ret ms->Forall(Inputs cvs)ms.
Proof.
  intros ops env p ctors params keys;induction keys;intros ms cvs hd hl hp hc hr;cbn[classMajors]in hr.
  - inversion hr;constructor.
  - apply bind_ok in hr as[m[hm hr]];apply bind_ok in hr as[[][hpin hr]];apply bind_ok in hr as[rest[ht hr]];
      inversion hr;subst;constructor;[eapply target_inputs;eassumption|exact(IHkeys rest cvs hd hl hp hc ht)].
Qed.
Theorem checked_inputs:forall ops env p ctors params rd ms cvs,
  DeclsClosed env->length cvs=InductiveBlocks.blockK p->Forall Closed params->
  (forall cs,In cs ctors->Forall CtorClosed cs)->
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Forall(Inputs cvs)ms.
Proof.
  intros ops env p ctors params rd ms cvs hd hl hp hc hr;unfold checkBlockClasses in hr;
    apply bind_ok in hr as[rd'[hread hr]];apply bind_ok in hr as[keys[hkeys hr]];apply bind_ok in hr as[majors[hm hr]];
    apply bind_ok in hr as[[][hg hr]];inversion hr;subst;exact(majors_inputs ops env p ctors params keys ms cvs hd hl hp hc hm).
Qed.
Theorem normals_inputs:forall ops env p tys table ms out cvs,
  Forall(Inputs cvs)ms->classesNfs ops env p tys table ms=ret out->Forall(Inputs cvs)out.
Proof.
  intros ops env p tys table ms;induction ms;intros out cvs hh hr;cbn[classesNfs]in hr.
  - inversion hr;constructor.
  - inversion hh as[|? ? hm ht];subst;apply bind_ok in hr as[es[he hr]];apply bind_ok in hr as[rest[hrest hr]];
      inversion hr;subst;constructor;[exact hm|exact(IHms rest cvs ht hrest)].
Qed.
Lemma former_closed:forall env cvs m ty,DeclsClosed env->Forall(fun cv=>Closed(cv_type cv))cvs->Inputs cvs m->
  classFormerTy env cvs m=ret ty->Closed ty.
Proof.
  intros env cvs m ty hd hc[ha[hctors hbound]]hr;unfold classFormerTy in hr;destruct(majorMember m)as[t|]eqn:ht.
  - inversion hr;subst;apply(proj1(Forall_forall _ _)hc);apply nth_In;exact(hbound t eq_refl).
  - destruct(Env_find env(majorInd m))as[ci|]eqn:hfind;try discriminate;destruct ci;try discriminate;
      inversion hr;subst ty;unfold Closed;rewrite levels_bound;exact(hd _ _ hfind).
Qed.
Lemma resultMap_Forall:forall A D(f:A->Result D)(P:D->Prop)xs ys,
  resultMapM f xs=ret ys->(forall x y,In x xs->f x=ret y->P y)->Forall P ys.
Proof.
  intros A D f P xs;induction xs;intros ys hr hp;cbn[resultMapM]in hr.
  - inversion hr;constructor.
  - apply bind_ok in hr as[y[hy hr]];apply bind_ok in hr as[rest[ht hr]];inversion hr;subst;
      constructor;[exact(hp a y(or_introl eq_refl)hy)|apply(IHxs rest ht);intros x z hx hz;exact(hp x z(or_intror hx)hz)].
Qed.
Theorem formers_closed:forall env cvs ms tys,DeclsClosed env->Forall(fun cv=>Closed(cv_type cv))cvs->
  Forall(Inputs cvs)ms->resultMapM(classFormerTy env cvs)ms=ret tys->Forall Closed tys.
Proof.
  intros env cvs ms tys hd hc hm hr;apply(resultMap_Forall _ _ _ _ _ _ hr);intros m ty hin ht;
    exact(former_closed env cvs m ty hd hc(proj1(Forall_forall _ _)hm m hin)ht).
Qed.
Lemma ctor_closed:forall ops env p tys rd ms c ca x,
  Forall Closed(majorArgs(nth c ms defaultMajor))->CtorClosed ca->
  (forall e,In e(majorNfs(nth c ms defaultMajor))->Closed(nfType e))->
  classCtorOf ops env p tys rd ms c ca=ret x->Closed(ctorDeclared x) /\ Closed(ctorWalked x).
Proof.
  intros ops env p tys rd ms c ca x hp hc hn hr;
    destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hr)as[e[pos[ihs[fvs[tail[ks[tyd[he[hname[hminor[hopen[hfields[hagree[hdecl ->]]]]]]]]]]]]]].
  cbn[ctorDeclared ctorWalked];split;[|exact(hn e he)].
  apply(instPis_closed _ _ _ hdecl hp);unfold targetCtorAt;destruct(majorMember(nth c ms defaultMajor));[exact hc|].
  unfold Closed;rewrite levels_bound;exact hc.
Qed.
Theorem constructors_closed:forall ops env p tys rd ms table initial out cvs,
  Forall(Inputs cvs)ms->Forall(fun e=>Closed(nfType e))table->
  classesNfs ops env p tys table initial=ret ms->classesCtors ops env p tys rd ms 0 ms=ret out->
  forall c x,In x(nth c out[])->Closed(ctorDeclared x) /\ Closed(ctorWalked x).
Proof.
  intros ops env p tys rd ms table initial out cvs hm ht hn hc c x hx.
  destruct(AcceptedRecursorStages.classes_ctor_runs _ _ _ _ _ _ _ _ _ hc)as[hlen hrows].
  assert(hcb:c<length ms).
  { destruct(Nat.lt_ge_cases c(length out));[lia|rewrite nth_overflow in hx by assumption;contradiction]. }
  destruct(hrows c _ (nth_error_nth' ms defaultMajor hcb))as[xs[hxs hrun]];cbn[Nat.add]in hrun.
  rewrite(nth_error_nth _ _ []hxs)in hx.
  assert(hinputs:Inputs cvs(nth c ms defaultMajor))by(apply(proj1(Forall_forall _ _)hm);apply nth_In;exact hcb).
  destruct hinputs as[hp[hctors hb]].
  assert(hout:Forall(fun x=>Closed(ctorDeclared x) /\ Closed(ctorWalked x))xs).
  { apply(resultMap_Forall _ _ _ _ _ _ hrun);intros ca z hin hgen;apply(ctor_closed ops env p tys rd ms c ca z hp(proj1(Forall_forall _ _)hctors ca hin));[|exact hgen].
    intros e he;apply(proj1(Forall_forall _ _)ht);exact(ClassCtorFacts.classesNfs_subset _ _ _ _ _ _ _ hn _ (nth_In ms defaultMajor hcb)e he). }
  exact(proj1(Forall_forall _ _)hout x hx).
Qed.
End ClassInputClosed.
Print Assumptions ClassInputClosed.checked_inputs.
Print Assumptions ClassInputClosed.constructors_closed.

(** Value semantics of Cached/ExprOpsC.instantiateListP. The array stays
    fixed while its live prefix shrinks. Both subtree and replacement
    cutoffs are retained. Structural fuel is proved sufficient for every
    reachable live prefix; it does not silently truncate substitution.
    Pointer/exclusivity memo representation is a separate obligation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity ListInstantiation CachedMap CachedState.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBulk.
Import BlockInstallation BlockPositivity CachedState.
Module L:=ListInstantiation.
Lemma reference_closed:forall e replace count d,bvarBound e<=d ->L.walk replace count e d=e.
Proof.
  induction e;intros replace count d hb;cbn[bvarBound]in hb;cbn[L.walk];try reflexivity.
  - assert(h:(n <? d)=true)by(apply Nat.ltb_lt;lia);rewrite h;reflexivity.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2|apply IHe3];lia.
  - f_equal;apply IHe;lia.
Qed.
Lemma instantiate_closed:forall e vs d,bvarBound e<=d ->L.instantiateList e vs d=e.
Proof. intros;rewrite L.instantiateList_equation;apply reference_closed;assumption. Qed.
Fixpoint walk(select:nat->nat->Expr)count e d:=
  if Nat.eqb count 0 then e else if Nat.leb(bvarBound e)d then e else match e with
  |EBVar i=>if i <? d then e else if i-d <? count then select(i-d)d else EBVar(i-count)
  |EApp f a=>EApp(walk select count f d)(walk select count a d)
  |ELam ty b=>ELam(walk select count ty d)(walk select count b(S d))
  |EForall ty b=>EForall(walk select count ty d)(walk select count b(S d))
  |ELet ty v b=>ELet(walk select count ty d)(walk select count v d)(walk select count b(S d))
  |EProj s i e=>EProj s i(walk select count e d)
  |_=>e end.
Theorem walk_reference:forall e select count d,walk select count e d=L.walk select count e d.
Proof.
  induction e;intros select count d;
    cbn[walk];destruct(Nat.eqb count 0)eqn:hz.
  all:try(apply Nat.eqb_eq in hz;subst count;symmetry;apply L.walk_zero).
  all:destruct(Nat.leb(bvarBound _)d)eqn:hb.
  all:try(symmetry;apply reference_closed;apply Nat.leb_le;exact hb).
  all:cbn[L.walk];try reflexivity;f_equal;auto.
Qed.
Fixpoint bounded fuel(vs:list Expr)count e d:=match fuel with
  |0=>e
  |S fuel=>walk(fun j d=>if j <? length vs then
      let w:=nth j vs(EBVar 0)in
      if Nat.eqb j 0 ||Nat.leb(bvarBound w)d then w else bounded fuel vs j w d
    else EBVar(d+j))count e d end.
Lemma firstn_nth:forall A(xs:list A)k i default,i<k ->k<=length xs ->
  nth i(firstn k xs)default=nth i xs default.
Proof.
  intros A xs k;revert xs;induction k as[|k ih];intros xs i default hi hk;[lia|].
  destruct xs as[|x xs];[cbn[length]in hk;lia|].
  destruct i;[reflexivity|cbn[firstn nth];apply ih;cbn[length]in hk;lia].
Qed.
Theorem bounded_reference:forall fuel vs count e d,count<=fuel ->count<=length vs ->
  bounded fuel vs count e d=L.instantiateList e(firstn count vs)d.
Proof.
  induction fuel as[|fuel ih];intros vs count e d hf hv.
  - assert(count=0)by lia;subst count;reflexivity.
  - cbn[bounded];rewrite walk_reference,L.instantiateList_equation.
    assert(hlen:length(firstn count vs)=count)by(rewrite length_firstn;apply Nat.min_l;lia).
    rewrite hlen;apply L.walk_ext;intros j dep hj.
    assert(hjv:(j <? length vs)=true)by(apply Nat.ltb_lt;lia);rewrite hjv.
    rewrite(firstn_nth Expr vs count j(EBVar 0)hj hv).
    rewrite firstn_firstn;rewrite Nat.min_l by lia.
    destruct(Nat.eqb j 0 || Nat.leb(bvarBound(nth j vs(EBVar 0)))dep)eqn:hc.
    + apply orb_true_iff in hc as[hz|hb].
      * apply Nat.eqb_eq in hz;subst j;reflexivity.
      * symmetry;apply instantiate_closed;apply Nat.leb_le;exact hb.
    + apply ih;lia.
Qed.
Definition instantiateListC e vs d:=bounded(length vs)vs(length vs)e d.
Theorem instantiateList_correct:forall e vs d,instantiateListC e vs d=L.instantiateList e vs d.
Proof. intros;unfold instantiateListC;rewrite bounded_reference by lia;rewrite firstn_all;reflexivity. Qed.
Definition instCCapC:=32000000.
Local Opaque instCCapC.
Definition InstValid m:=CachedMap.Valid(fun key v=>let '(e,vs,d):=key in v=L.instantiateList e vs d)m.
Definition setInst s m:=mkCState(constTyAt s)(constValAt s)(ruleRhsAt s)(modeMemos s)
  (lsimpC s)(lnzC s)(eqvC s)m(eagerMemos s).
Definition instListM e vs d:CheckCM Expr:=fun s=>
  if Nat.leb(bvarBound e)d then ret(e,s)else
  match CachedMap.get instKeyDec(instC s)(e,vs,d)with
  |Some v=>ret(v,s)
  |None=>let mp:=if length(instC s) <? instCCapC then instC s else []in
      let v:=instantiateListC e vs d in ret(v,setInst s(CachedMap.put instKeyDec mp(e,vs,d)v))end.
Theorem instList_correct:forall e vs d s,InstValid(instC s) ->exists out,
  instListM e vs d s=ret(L.instantiateList e vs d,out) /\InstValid(instC out).
Proof.
  intros e vs d s hs;unfold instListM;destruct(Nat.leb(bvarBound e)d)eqn:hc.
  - exists s;split;[rewrite instantiate_closed by(apply Nat.leb_le;exact hc);reflexivity|exact hs].
  - destruct(CachedMap.get instKeyDec(instC s)(e,vs,d))as[v|]eqn:hg.
    + exists s;split;[|exact hs].
      pose proof(CachedMap.get_valid instKeyDec(fun key v=>let '(e,vs,d):=key in v=L.instantiateList e vs d)
        (instC s)hs(e,vs,d)v hg)as hv;rewrite hv;reflexivity.
    + rewrite instantiateList_correct;eexists;split;[reflexivity|].
      apply CachedMap.put_valid;[destruct(length(instC s) <? instCCapC);[exact hs|constructor]|reflexivity].
Qed.
End CachedBulk.
Print Assumptions CachedBulk.instantiateList_correct.
Print Assumptions CachedBulk.instList_correct.

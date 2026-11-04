(** The exact two-simplification, two-direction level-equivalence cache from
    Cached/StateC.lean. Equal inputs write no entry; exhausted comparisons
    retain simplifications but never cache an undecided result. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax SyntaxEquality LevelCompare BlockInstall CachedMap CachedState.
Import ListNotations.
Unset Implicit Arguments.
Module CachedLevels.
Import BlockInstallation CachedState.
Local Opaque UniverseCompare.defaultFuel.
Definition SimpValid m:=CachedMap.Valid(fun l v=>v=Level_simplify l)m.
Definition EqValid m:=CachedMap.Valid(fun p b=>UniverseCompare.isEquiv(fst p)(snd p)=Some b)m.
Record Valid s:Prop:=mkValid{simpValid:SimpValid(lsimpC s);eqValid:EqValid(eqvC s)}.
Definition simplifyMemo(m:list(Level*Level))l:=match CachedMap.get level_eq_dec m l with
  |Some v=>(v,m)|None=>let v:=Level_simplify l in(v,CachedMap.put level_eq_dec m l v)end.
Definition compareSimplified l r:=if Level_eqb l r then Some true else
  UniverseCompare.andThen(UniverseCompare.leqCore UniverseCompare.defaultFuel l r 0%Z)
    (fun _=>UniverseCompare.leqCore UniverseCompare.defaultFuel r l 0%Z).
Definition setLevels s sm em:=mkCState(constTyAt s)(constValAt s)(ruleRhsAt s)(modeMemos s)
  sm(lnzC s)em(instC s)(eagerMemos s).
Definition saveResult em l r(b:option bool):=match b with
  |Some b=>CachedMap.put levelPairDec em(l,r)b|None=>em end.
Definition isEquivLM l r:CheckCM(option bool):=fun s=>
  if Level_eqb l r then ret(Some true,s)else
  match CachedMap.get levelPairDec(eqvC s)(l,r)with
  |Some b=>ret(Some b,s)
  |None=>let '(ls,sm):=simplifyMemo(lsimpC s)l in
         let '(rs,sm):=simplifyMemo sm r in
         let b:=compareSimplified ls rs in ret(b,setLevels s sm(saveResult(eqvC s)l r b))end.
Lemma simplify_correct:forall m l,SimpValid m ->fst(simplifyMemo m l)=Level_simplify l.
Proof.
  intros m l hm;unfold simplifyMemo;destruct(CachedMap.get level_eq_dec m l)as[v|]eqn:hg;[|reflexivity].
  exact(CachedMap.get_valid level_eq_dec(fun l v=>v=Level_simplify l)m hm l v hg).
Qed.
Lemma simplify_preserves:forall m l,SimpValid m ->SimpValid(snd(simplifyMemo m l)).
Proof.
  intros m l hm;unfold simplifyMemo;destruct(CachedMap.get level_eq_dec m l);[exact hm|].
  apply CachedMap.put_valid;[exact hm|reflexivity].
Qed.
Lemma compare_reference:forall l r,Level_eqb l r=false ->
  compareSimplified(Level_simplify l)(Level_simplify r)=UniverseCompare.isEquiv l r.
Proof. intros l r he;unfold UniverseCompare.isEquiv;rewrite he;reflexivity. Qed.
Lemma save_preserves:forall em l r b,EqValid em ->UniverseCompare.isEquiv l r=b ->EqValid(saveResult em l r b).
Proof.
  intros em l r[b|]hm he;[|exact hm].
  apply CachedMap.put_valid;[exact hm|exact he].
Qed.
Theorem correct:forall l r s,Valid s ->exists out,
  isEquivLM l r s=ret(UniverseCompare.isEquiv l r,out) /\Valid out.
Proof.
  intros l r s hs;unfold isEquivLM;destruct(Level_eqb l r)eqn:he.
  - exists s;split;[unfold UniverseCompare.isEquiv;rewrite he;reflexivity|exact hs].
  - destruct(CachedMap.get levelPairDec(eqvC s)(l,r))as[b|]eqn:hg.
    + exists s;split;[|exact hs].
      pose proof(CachedMap.get_valid levelPairDec(fun p b=>UniverseCompare.isEquiv(fst p)(snd p)=Some b)
        (eqvC s)(eqValid _ hs)(l,r)b hg)as hb;cbn[fst snd]in hb;rewrite hb;reflexivity.
    + pose proof(simplify_correct(lsimpC s)l(simpValid _ hs))as hl.
      pose proof(simplify_preserves(lsimpC s)l(simpValid _ hs))as hsm.
      destruct(simplifyMemo(lsimpC s)l)as[ls sm]eqn:hls;cbn[fst snd]in hl,hsm;subst ls.
      pose proof(simplify_correct sm r hsm)as hr.
      pose proof(simplify_preserves sm r hsm)as hsm'.
      destruct(simplifyMemo sm r)as[rs sm']eqn:hrs;cbn[fst snd]in hr,hsm';subst rs.
      rewrite(compare_reference l r he);eexists;split;[reflexivity|].
      constructor;[exact hsm'|apply save_preserves;[exact(eqValid _ hs)|reflexivity]].
Qed.
Theorem preserves:forall l r s b out,Valid s ->isEquivLM l r s=ret(b,out) ->
  b=UniverseCompare.isEquiv l r /\Valid out.
Proof. intros l r s b out hs hx;destruct(correct l r s hs)as[t[he ht]];rewrite hx in he;inversion he;subst;auto. Qed.
Theorem flush_valid:forall s,Valid s ->Valid(flushed s).
Proof. intros s hs;constructor;[exact(simpValid _ hs)|exact(eqValid _ hs)]. Qed.
Theorem empty_valid:Valid empty.
Proof. constructor;apply CachedMap.empty_valid. Qed.
Fixpoint isEquivListLM ls rs:CheckCM(option bool):=match ls,rs with
  |[],[]=>retC(Some true)
  |l::ls,r::rs=>bindC(isEquivLM l r)(fun b=>match b with
    |Some true=>isEquivListLM ls rs|_=>retC b end)
  |_,_=>retC(Some false)end.
Theorem list_correct:forall ls rs s,Valid s ->exists out,
  isEquivListLM ls rs s=ret(UniverseCompare.isEquivList ls rs,out) /\Valid out.
Proof.
  induction ls as[|l ls ih];intros[|r rs]s hs;try(exists s;split;[reflexivity|exact hs]).
  cbn[isEquivListLM];unfold bindC.
  destruct(correct l r s hs)as[t[ht hv]];rewrite ht;cbn[bind fst snd].
  destruct(UniverseCompare.isEquiv l r)as[[]|]eqn:hb.
  - destruct(ih rs t hv)as[out[ho hv']];exists out;split;[|exact hv'].
    cbn[UniverseCompare.isEquivList];rewrite hb;exact ho.
  - exists t;split;[cbn[UniverseCompare.isEquivList];rewrite hb;reflexivity|exact hv].
  - exists t;split;[cbn[UniverseCompare.isEquivList];rewrite hb;reflexivity|exact hv].
Qed.
End CachedLevels.
Print Assumptions CachedLevels.correct.
Print Assumptions CachedLevels.list_correct.

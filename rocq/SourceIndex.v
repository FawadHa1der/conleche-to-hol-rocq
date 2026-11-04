(** Sequential FEnv indexing with the source counter, overlay, prefix bound
    and projection-table gating. Association lists implement finite-map
    lookup; the parallel deferred FBase layer is not covered here. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIndex.
Definition Index:=list(Name*(nat*ConstantInfo)).
Fixpoint getIndex(idx:Index)n:=match idx with
  | []=>None|(key,v)::rest=>if Name_eqb key n then Some v else getIndex rest n end.
Fixpoint build cs : nat*Index:=match cs with
  | []=>(0,[])|ci::rest=>let '(counter,idx):=build rest in
      (S counter,(ci_name ci,(counter,ci))::idx)end.
Fixpoint indexSpec cs:Index:=match cs with
  | []=>[]|ci::rest=>(ci_name ci,(length rest,ci))::indexSpec rest end.
Theorem build_spec : forall cs,build cs=(length cs,indexSpec cs).
Proof. induction cs as[|ci cs ih];[reflexivity|cbn[build];rewrite ih;reflexivity]. Qed.
Theorem get_spec : forall cs n,option_map snd(getIndex(indexSpec cs)n)=find_const cs n.
Proof.
  induction cs as[|ci cs ih];intro n;[reflexivity|].
  cbn[indexSpec getIndex find_const];destruct(Name_eqb(ci_name ci)n);[reflexivity|apply ih].
Qed.
Theorem get_bound : forall cs n counter ci,getIndex(indexSpec cs)n=Some(counter,ci) ->counter<length cs.
Proof.
  induction cs as[|x cs ih];intros n counter ci h;[discriminate|].
  cbn[indexSpec getIndex]in h;destruct(Name_eqb(ci_name x)n).
  - inversion h;subst;cbn[length];lia.
  - specialize(ih n counter ci h);cbn[length];lia.
Qed.
Record Indexed:=mkIndexed{
  environment:Env;index:Index;visibleBelow:nat;ovl:list ConstantInfo;tableIndex:list ProjTable
}.
Definition make env:=let '(counter,idx):=build(env_consts env)in
  mkIndexed env idx counter[](env_tables env).
Definition indexedFind fe n bound:=match getIndex(index fe)n with
  | Some(counter,ci)=>if Nat.ltb counter bound then Some ci else None|None=>None end.
Definition find fe n:=match ovl fe with
  | []=>indexedFind fe n(visibleBelow fe)
  | xs=>match find_const xs n with Some ci=>Some ci|None=>indexedFind fe n(visibleBelow fe+length xs)end end.
Definition restrictTo fe k:=mkIndexed(environment fe)(index fe)k(ovl fe)(tableIndex fe).
Definition push fe ci:=mkIndexed(mkEnv(ci::env_consts(environment fe))(env_tables(environment fe)))
  ((ci_name ci,(visibleBelow fe,ci))::index fe)(S(visibleBelow fe))(ovl fe)(tableIndex fe).
Definition pushTable fe t:=mkIndexed(mkEnv(env_consts(environment fe))(t::env_tables(environment fe)))
  (index fe)(visibleBelow fe)(ovl fe)(t::tableIndex fe).
Fixpoint pushTables ts fe:=match ts with[]=>fe|t::rest=>pushTables rest(pushTable fe t)end.
Definition overlay fe new:=mkIndexed(mkEnv(new++env_consts(environment fe))(env_tables(environment fe)))
  (index fe)(visibleBelow fe)(new++ovl fe)(tableIndex fe).
Definition rawTable fe n:=find_table(tableIndex fe)n.
Definition findTable fe n:=match find fe n with Some _=>rawTable fe n|None=>None end.
Definition findProj fe n i:=match findTable fe n with
  | Some t=>if Nat.ltb i(pt_numFields t)then Some(ProjTable_entry t i)else None|None=>None end.
Theorem make_find : forall env n,find(make env)n=Env_find env n.
Proof.
  intros env n;unfold make;rewrite build_spec.
  change((match getIndex(indexSpec(env_consts env))n with
    |Some(counter,ci)=>if Nat.ltb counter(length(env_consts env))then Some ci else None|None=>None end)=Env_find env n).
  pose proof(get_spec(env_consts env)n)as he;unfold Env_find.
  destruct(getIndex(indexSpec(env_consts env))n)as[[counter ci]|]eqn:hg.
  - assert(hb:Nat.ltb counter(length(env_consts env))=true)by(apply Nat.ltb_lt;eapply get_bound;exact hg).
    rewrite hb;exact he.
  - exact he.
Qed.
Theorem push_make : forall env ci,push(make env)ci=make(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci;unfold push,make;rewrite build_spec;cbn[environment index visibleBelow ovl tableIndex env_consts env_tables build].
  rewrite build_spec;reflexivity.
Qed.
Theorem table_make : forall env t,pushTable(make env)t=make(mkEnv(env_consts env)(t::env_tables env)).
Proof. intros env t;unfold make,pushTable;rewrite !build_spec;reflexivity. Qed.
Theorem make_table : forall env n,findTable(make env)n=Env_findTable env n.
Proof.
  intros env n;unfold findTable,Env_findTable;rewrite make_find.
  destruct(Env_find env n);[|reflexivity];unfold rawTable,make;rewrite build_spec;reflexivity.
Qed.
Theorem make_projection : forall env n i,findProj(make env)n i=Env_findProj env n i.
Proof. intros;unfold findProj,Env_findProj;rewrite make_table;reflexivity. Qed.
End SourceIndex.
Print Assumptions SourceIndex.make_find.
Print Assumptions SourceIndex.make_projection.

(** TargetClasses.lean: the concrete own/outside class projections at a
    retained source recursor row. Raw prefix domains are peeled from that
    row's stored type; successful type reading is established separately
    by the source checker. Outside frames evaluate the actual key at the
    source rule-prefix depth and retain the environment below that depth. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping HoleMono CtorReturn
  StoredLfpDatum StoredClassFamily.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTargetClasses.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Definition Row:Type:=(ConstantVal*(TargetMajor*list Expr))%type.
Definition defaultRow:Row:=(InductiveBlocks.defaultCV,(defaultMajor,[])).
Definition major(out:list Row)c:=fst(snd(nth c out defaultRow)).
Definition rawDomains(p:InductiveBlocks.BlockShape)(out:list Row)c:=
  match nth_error out c with None=>[]|Some row=>
  match InductiveBlocks.stripPis(S(InductiveBlocks.majorIdxAt p c))(cv_type(fst row))with
  |Some(domains,_)=>domains|None=>[]end end.
Definition prefixDomains p out c:=firstn(InductiveBlocks.rulePrefixAt p c)(rawDomains p out c).
Section Classes.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(outside:nat->StoredLfpDatum.Data V)
  (outsideMember:nat->nat)(outsideCv:nat->ConstantVal)
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)(out:list Row)
  (phi:Name->nat)(rho:nat->V).
Definition datum c:=match majorMember(major out c)with Some _=>own|None=>outside c end.
Definition levels c:=match majorMember(major out c)with Some _=>phi
  |None=>UniverseCompare.substFn phi(cv_lparams(outsideCv c))(majorLevels(major out c))end.
Definition member c:=match majorMember(major out c)with Some _=>InductiveBlocks.recTgtAt p c|None=>outsideMember c end.
Definition keyValues xs c:=map(fun e=>interp cval env phi(HoleMonotonicity.consList xs rho)
  (readAt(InductiveBlocks.rulePrefixAt p c)e))(majorArgs(major out c)).
Definition frame xs c:=match majorMember(major out c)with
  |Some _=>HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)rho
  |None=>HoleMonotonicity.consList(keyValues xs c)
    (fun j=>HoleMonotonicity.consList xs rho(j+InductiveBlocks.rulePrefixAt p c))end.
Definition guard xs c:=match majorMember(major out c)with
  |Some _=>HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues own)(StoredLfpDatum.frozenEnv own)phi
    rho(StoredLfpDatum.params own phi)(firstn(InductiveBlocks.bs_nP p)xs) /\
    HoleMonotonicity.SpineFit cval env phi rho(prefixDomains p out c)xs
  |None=>HoleMonotonicity.SpineFit cval env phi rho(prefixDomains p out c)xs end.
Definition indices xs:=StoredClassFamily.indices C M H datum levels(frame xs)member(guard xs).
Definition carrier xs:=StoredClassFamily.carrier C M H datum levels(frame xs)member.
Definition injection:=StoredClassFamily.injection datum levels member.
Definition fitted xs:=StoredClassFamily.fitted C M H datum levels(frame xs)member.
Definition indexLevel c:=StoredLfpDatum.indexLevel(datum c)(member c)(levels c).
Definition numIndices c:=match majorMember(major out c)with
  |Some _=>length(StoredLfpDatum.indexFields own(InductiveBlocks.recTgtAt p c)phi)
  |None=>majorNumIndices(major out c)end.
Theorem prefix_fit:forall xs c,guard xs c->HoleMonotonicity.SpineFit cval env phi rho(prefixDomains p out c)xs.
Proof. intros xs c;unfold guard;destruct(majorMember(major out c));[intros[_ fit];exact fit|exact(fun fit=>fit)]. Qed.
Theorem unguarded:forall xs c,~guard xs c->indices xs c=P.empty C M.
Proof. intros xs c;exact(StoredClassFamily.unguarded C M H datum levels(frame xs)member(guard xs)c). Qed.
Theorem outside_datum:forall c,majorMember(major out c)=None->datum c=outside c.
Proof. intros c none;unfold datum;rewrite none;reflexivity. Qed.
Theorem own_datum:forall c m,majorMember(major out c)=Some m->datum c=own.
Proof. intros c m own_major;unfold datum;rewrite own_major;reflexivity. Qed.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Theorem outside_frame:forall xs c,majorMember(major out c)=None->
  length xs=InductiveBlocks.rulePrefixAt p c->frame xs c=HoleMonotonicity.consList(keyValues xs c)rho.
Proof.
  intros xs c none len;unfold frame;rewrite none.
  assert(base:(fun j=>HoleMonotonicity.consList xs rho(j+InductiveBlocks.rulePrefixAt p c))=rho).
  { apply TupleExt;intro j;rewrite ConstructorReturnReading.consList_high by lia.
    replace(j+InductiveBlocks.rulePrefixAt p c-length xs)with j by lia;reflexivity. }
  rewrite base;reflexivity.
Qed.
Theorem guarded_outside_frame:forall xs c,majorMember(major out c)=None->guard xs c->
  length(prefixDomains p out c)=InductiveBlocks.rulePrefixAt p c->
  frame xs c=HoleMonotonicity.consList(keyValues xs c)rho.
Proof.
  intros xs c none hg len;apply outside_frame;[exact none|].
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _(prefix_fit xs c hg))as size.
  lia.
Qed.
End Classes.
End SourceTargetClasses.
Print Assumptions SourceTargetClasses.guarded_outside_frame.

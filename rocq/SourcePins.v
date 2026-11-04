(** Exact source basis/quotient/And recognition and declared inductive
    parameter-count guard. Parsing emits records; these tests belong to the
    declaration dispatcher, not to the parser. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BasisSyntax SourceCanon.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePins.
Module B:=BasisSyntax.
Module C:=SourceCanon.
Definition rawDeclarations kind:=match kind with
  | BasisEq=>B.eqBasis|BasisNat=>B.natBasis|BasisEmpty=>B.emptyBasis
  | BasisFalse=>B.falseBasis|BasisQuot=>B.quotBasis end.
Definition basisPinHit block:=
  match find(fun kind=>list_Name_eqb(map ci_name(rawDeclarations kind))(map ci_name block))
      [BasisEq;BasisNat;BasisEmpty;BasisFalse]with
  | Some kind=>if C.listEqFast block(rawDeclarations kind)then Some kind else None
  | None=>None end.
Definition quotientSlot k:=match k with QType=>0|QCtor=>1|QLift=>2|QInd=>3|QSound=>4 end.
Definition quotientPin k:=toConstantVal(nth(quotientSlot k)B.quotBasis(CIAxiom(mkConstantVal NAnon[](EBVar 0)))).
Definition quotPinHit k cv:=C.valEqFast cv(quotientPin k).
Theorem basis_hit : forall block kind,basisPinHit block=Some kind ->
  In kind[BasisEq;BasisNat;BasisEmpty;BasisFalse] /\
  map ci_name(rawDeclarations kind)=map ci_name block /\
  map C.canonInfo block=map C.canonInfo(rawDeclarations kind).
Proof.
  intros block kind h;unfold basisPinHit in h.
  destruct(find _ _)as[k|]eqn:hf;[|discriminate].
  destruct(C.listEqFast block(rawDeclarations k))eqn:he;[|discriminate];inversion h;subst k.
  apply find_some in hf as[hk hn];apply list_Name_eqb_eq in hn;apply C.listEqFast_spec in he;auto.
Qed.
Theorem quotient_hit : forall k cv,quotPinHit k cv=true <->C.canonVal cv=C.canonVal(quotientPin k).
Proof. intros;apply C.valEqFast_spec. Qed.
Theorem basis_self : forall kind,kind<>BasisQuot ->basisPinHit(rawDeclarations kind)=Some kind.
Proof. intros kind hn;destruct kind;try reflexivity;contradiction. Qed.
Theorem quotient_self : forall k,quotPinHit k(quotientPin k)=true.
Proof. intros k;apply quotient_hit;reflexivity. Qed.
Definition andName:=NStr NAnon[65;110;100].
Definition andIntroName:=NStr andName[105;110;116;114;111].
Definition andRecName:=NStr andName[114;101;99].
Definition andRaw:=CIInd(mkConstantVal andName[](EForall B.prop(EForall B.prop B.prop)))
  (mkIndCapsAll false NAnon 0 0 false 0 false(Some[])[andName]2[andIntroName]).
Definition andIntroRaw:=CICtor(mkConstantVal andIntroName[]
  (EForall B.prop(EForall B.prop(EForall(EBVar 1)(EForall(EBVar 1)
    (B.ap2(EConst andName[])(EBVar 3)(EBVar 2)))))))2 2.
Definition andRecMotive:=EForall(B.ap2(EConst andName[])(EBVar 1)(EBVar 0))(ESort B.u).
Definition andRecMinor:=EForall(EBVar 2)(EForall(EBVar 2)
  (EApp(EBVar 2)(B.ap4(EConst andIntroName[])(EBVar 4)(EBVar 3)(EBVar 1)(EBVar 0)))).
Definition andRecRaw:=CIRec(mkConstantVal andRecName[uParamName]
  (EForall B.prop(EForall B.prop(EForall andRecMotive(EForall andRecMinor
    (EForall(B.ap2(EConst andName[])(EBVar 3)(EBVar 2))(EApp(EBVar 2)(EBVar 0))))))))4 4
  [B.rule andIntroName 2(ELam B.prop(ELam B.prop(ELam andRecMotive(ELam andRecMinor
    (ELam(EBVar 3)(ELam(EBVar 3)(B.ap2(EBVar 2)(EBVar 1)(EBVar 0))))))))].
Definition andPin:=[andRaw;andIntroRaw;andRecRaw].
Definition andPinNames:=[andName;andIntroName;andRecName].
Definition andPinOk d:=match d with
  | DeclInd block np=>negb(existsb(fun ci=>Name_mem(ci_name ci)andPinNames)block) ||
      (Nat.eqb np 2 &&C.listEqFast block andPin)
  | DeclAxiom cv|DeclDefn cv _ _|DeclThm cv _|DeclOpaque cv _|DeclQuot _ cv=>
      negb(Name_mem(cv_name cv)andPinNames)
  | DeclBasis _=>true end.
Fixpoint piSortTeleLen e:=match e with
  | EForall _ body=>option_map S(piSortTeleLen body)|ESort _=>Some 0|_=>None end.
Definition indParamsOk np block:=forallb(fun ci=>match ci with
  | CIInd cv _=>match piSortTeleLen(cv_type cv)with Some n=>Nat.leb np n|None=>true end
  | CICtor _ n _=>Nat.eqb n np|_=>true end)block.
Theorem parameters_checked : forall np block,indParamsOk np block=true ->
  (forall cv caps n,In(CIInd cv caps)block ->piSortTeleLen(cv_type cv)=Some n ->np<=n) /\
  (forall cv n nf,In(CICtor cv n nf)block ->n=np).
Proof.
  intros np block h;unfold indParamsOk in h;rewrite forallb_forall in h;split.
  - intros cv caps n hi he;specialize(h _ hi);cbn in h;rewrite he in h;apply Nat.leb_le;exact h.
  - intros cv n nf hi;specialize(h _ hi);cbn in h;apply Nat.eqb_eq;exact h.
Qed.
Example and_self : andPinOk(DeclInd andPin 2)=true.
Proof. reflexivity. Qed.
Example and_wrong_parameters : andPinOk(DeclInd andPin 1)=false.
Proof. reflexivity. Qed.
Example basis_metadata_ignored : basisPinHit[CIInd(toConstantVal B.falseRaw)B.defaultCaps;B.falseRecRaw]=Some BasisFalse.
Proof. reflexivity. Qed.
Example quotient_wrong_kind : quotPinHit QCtor(quotientPin QType)=false.
Proof. reflexivity. Qed.
End SourcePins.
Print Assumptions SourcePins.basis_hit.
Print Assumptions SourcePins.parameters_checked.

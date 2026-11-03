(** Non-point Nat recursion forces a natural-number major, allowing source
    preparation to compose through the final application argument. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Omega NatModel Syntax Denotes Semantics
  BasisSyntax BlockInstall OpenTyping SourceFrame SourceContext SourceClaims SourceSpines
  SourceArgumentReduction SpineModel NatIota.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNatMajor.
Import BlockInstallation OpenTyping SourceFrame SourceContext.
Module B:=BasisSyntax.
Module N:=NatValues.
Section Major.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Hypothesis find_rec:Env_find env natRecName=Some B.natRecRaw.
Hypothesis val_rec:forall psi,em_cval m natRecName psi=@N.natRecV V C M H(psi uParamName).
Let cv:=em_cval m.
Theorem reduction : forall d l motive z s major prepared,
  SourceClaims.Red env m phi d major prepared ->
  SourceClaims.Red env m phi d(mkAppN(EConst natRecName[l])[motive;z;s;major])
    (mkAppN(EConst natRecName[l])[motive;z;s;prepared]).
Proof.
  intros d l motive z s major prepared hr.
  apply SourceArgumentReduction.arg;[exact hr|].
  intros gamma rho hc hs hg hw hn.
  change(WellDenoted cv env phi rho(readAt d(mkAppN(EConst natRecName[l])[motive;z;s;major])))in hw.
  change(interp cv env phi rho(readAt d(mkAppN(EConst natRecName[l])[motive;z;s;major]))<>pt)in hn.
  rewrite SourceSpines.reading in hw,hn.
  change(readAt d(EConst natRecName[l]))with(EConst natRecName[l])in hw,hn.
  destruct(@SpineModel.wellDenoted_spine_inv V ST cv env phi(map(readAt d)[motive;z;s;major])
    (EConst natRecName[l])rho hw)as[_[_ hslots]].
  assert(hhead:interp cv env phi rho(EConst natRecName[l])=@N.natRecV V C M H(Level_eval phi l)).
  { unfold cv;cbn[interp];rewrite find_rec,val_rec;reflexivity. }
  rewrite SpineModel.interp_apps,hhead in hn;rewrite hhead in hslots;cbn[map]in hslots,hn.
  destruct(@NatIota.natRec_spine_domains V C M H(Level_eval phi l)_ _ _ _ hslots hn)as[_[_[_ hnOmega]]].
  intro he;change(interp cv env phi rho(readAt d major)=pt)in he.
  rewrite he in hnOmega;exact(@N.pt_not_mem_omega V C M H hnOmega).
Qed.
End Major.
End SourceNatMajor.
Print Assumptions SourceNatMajor.reduction.

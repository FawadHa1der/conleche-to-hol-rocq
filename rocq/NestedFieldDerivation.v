(** Executed field telescopes compose the full keyed positivity derivation
    and its exact normal-form record provenance. The input frame discipline
    is the one supplied by the checked source constructor crests. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame ParameterContextBridge
  NestedPosDeriv NestedPosRecords.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFieldDerivation.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Extraction.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Definition RunDeriv(rec:Walk):Prop:=forall prog dep kb e st kind nf out,
  rec prog dep kb e st=ret(kind,(nf,out))->hiAt ctx(length prog)<=dep->
  SourceFrame.Frame dep e->ProgScoped ctx prog->NestedPosRecords.Cache ops env ctx st->
  NestedPosRecords.Cache ops env ctx out /\exists trees,
    PosD ops env ctx(field prog dep kb e kind nf)trees /\NestedPosRecords.NodesIn ops env ctx st out trees.
Variables(rec:Walk)(derived:RunDeriv rec).
Theorem fields:forall n prog base j cur st ks nds res out,
  nestFields rec prog base n j cur st=ret(ks,(nds,(res,out)))->
  hiAt ctx(length prog)<=base+j->SourceFrame.Frame(base+j)cur->ProgScoped ctx prog->
  NestedPosRecords.Cache ops env ctx st->
  NestedPosRecords.Cache ops env ctx out /\exists trees,
    PosD ops env ctx(tele prog base n j cur ks nds res)trees /\NestedPosRecords.NodesIn ops env ctx st out trees.
Proof.
  induction n;intros prog base j cur st ks nds res out run lower framed scoped cached.
  - cbn[nestFields]in run;inversion run;subst;split;[exact cached|exists[];split;[constructor|]].
    apply NestedPosRecords.nodes_nil;reflexivity.
  - destruct cur;try discriminate;cbn[nestFields]in run.
    apply bind_ok in run as[[kind[nd mid]][head run]].
    apply bind_ok in run as[[rest[more[leaf last]]][tail run]];inversion run;subst ks nds res out.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ framed)as[domain[body_scope[body_bound body_leaves]]].
    destruct(derived prog(base+j)0 cur1 st kind nd mid head lower domain scoped cached)
      as[middle[trees[positive records]]].
    assert(opened:SourceFrame.Frame(base+S j)(instantiate1 cur2(EFVar(base+j)cur1)0)).
    { replace(base+S j)with(S(base+j))by lia;apply SourceFrame.frame_open;assumption. }
    destruct(IHn prog base(S j)_ mid rest more leaf last tail ltac:(lia)opened scoped middle)
      as[final[forest[telescope later]]].
    split;[exact final|exists(trees++forest);split;[constructor;assumption|]].
    exact(NestedPosRecords.nodes_trans ops env ctx st mid last trees forest records later).
Qed.
End Extraction.
End NestedFieldDerivation.
Print Assumptions NestedFieldDerivation.fields.

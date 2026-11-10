(** A cached field traversal retains framed normalized domains and its
    final open body. Its recursive query witnesses combine at one finite
    pure fuel; the recursive walk contract is discharged by nestPos. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceReduction
  ResultRefinement BlockPositivityRefinement CachedState CachedInvariant CachedDeclarationChecks CachedBlockPositivity.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNestFieldsSimulation.
Import BlockInstallation BlockPositivity SourceFrame ResultRefinement CachedState CachedInvariant CachedDeclarationChecks.
Module K:=CachedBlockPositivity.
Fixpoint Domains d ds:Prop:=match ds with[]=>True|a::ds=>Frame d a/\Domains(S d)ds end.
Theorem close:forall ds d body,Domains d ds->Frame(d+length ds)body->Frame d(closeTelescope ds d body).
Proof.
  intro ds;induction ds;intros d body hd hb;cbn[closeTelescope];[cbn[length]in hb;rewrite Nat.add_0_r in hb;exact hb|].
  destruct hd as[ha ht];apply frame_inferred_pi;[exact ha|apply IHds;[exact ht|]].
  replace(S d+length ds)with(d+length(a::ds))by(cbn[length];lia);exact hb.
Qed.
Definition Walks mode env(r:K.Walk)(p:nat->Walk):Prop:=forall prog d kb e st s kind normal st' out,
  CSOK mode env s->Frame d e->r prog d kb e st s=ret((kind,(normal,st')),out)->
  CSOK mode env out/\Frame d normal/\exists fuel,p fuel prog d kb e st=ret(kind,(normal,st')).
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:K.Walk)(p:nat->Walk).
Hypothesis calls:Walks mode env r p.
Hypothesis mono:forall f g,f<=g->BlockPositivityRefinement.Walks(p f)(p g).
Theorem fields:forall n prog base j cur st s ks nds tail st' out,
  CSOK mode env s->Frame(base+j)cur->
  K.nestFields r prog base n j cur st s=ret((ks,(nds,(tail,st'))),out)->
  CSOK mode env out/\Domains(base+j)nds/\length nds=n/\length ks=n/\Frame(base+j+n)tail/\
  exists fuel,nestFields(p fuel)prog base n j cur st=ret(ks,(nds,(tail,st'))).
Proof.
  intro n;induction n as[|n ih];intros prog base j cur st s ks nds tail st' out hs hf hr;cbn[K.nestFields]in hr.
  - inversion hr;subst;split;[exact hs|split;[exact I|split;[reflexivity|split;[reflexivity|split]]]].
    + replace(base+j+0)with(base+j)by lia;exact hf.
    + exists 0;reflexivity.
  - destruct cur;try discriminate;apply SourceReduction.frame_pi in hf as[ha[hw[hb hl]]].
    apply bind_run in hr as[[k[normal postSt]][post[hc hr]]].
    apply bind_run in hr as[[rest[doms[body finalSt]]][final[ht hr]]];inversion hr;subst ks nds tail st' out.
    destruct(calls prog(base+j)0 cur1 st s k normal postSt post hs ha hc)as[hp[hn[f hfu]]].
    assert(hopened:Frame(base+S j)(instantiate1 cur2(EFVar(base+j)cur1)0)).
    { replace(base+S j)with(S(base+j))by lia;apply frame_open;assumption. }
    cbn[fst snd]in ht.
    destruct(ih prog base(S j)(instantiate1 cur2(EFVar(base+j)cur1)0)postSt post rest doms body finalSt final hp hopened ht)
      as[ho[hds[hlen[hklen[hbody[g hgu]]]]]].
    split;[exact ho|split;[split;[exact hn|replace(S(base+j))with(base+S j)by lia;exact hds]|]].
    split;[cbn[length];lia|split;[cbn[length];lia|split]].
    + replace(base+j+S n)with(base+S j+n)by lia;exact hbody.
    + exists(Nat.max f g);cbn[nestFields].
      rewrite(mono f(Nat.max f g)ltac:(lia)prog(base+j)0 cur1 st(k,(normal,postSt))hfu);cbn[bind ret fst snd].
      rewrite(BlockPositivityRefinement.fields(p g)(p(Nat.max f g))(mono g(Nat.max f g)ltac:(lia))prog base n(S j)
        (instantiate1 cur2(EFVar(base+j)cur1)0)postSt(rest,(doms,(body,finalSt)))hgu);reflexivity.
Qed.
End Simulation.
End CachedNestFieldsSimulation.
Print Assumptions CachedNestFieldsSimulation.fields.

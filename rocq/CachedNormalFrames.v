(** Pure output frames for native arithmetic and delta unfolding, used by
    the cached whnf loop's continued recursive calls. No arithmetic semantic
    law is needed to establish these syntax facts. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity CoreLiterals CoreNative CoreReduction
  SourceFrame SourceSpines SourceConstants SourceNative SourceScopes CachedIotaLists CachedStoredFrames.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNormalFrames.
Import BlockInstallation BlockPositivity SourceFrame.
Theorem native:forall ops env d e v,CoreNative.reduceNat ops env d e=ret(Some v) ->Frame d v.
Proof.
  intros ops env d e v hr;unfold CoreNative.reduceNat in hr;destruct e;try discriminate.
  destruct e1;try discriminate.
  - destruct l;try discriminate.
    destruct(Name_eqb n natSuccName&&CoreLiterals.natLitSupported env);[|discriminate].
    apply bind_ok in hr as[w[hw hr]];destruct(CoreLiterals.rawNatLit w);try discriminate.
    inversion hr;subst;apply SourceConstants.closed_frame;reflexivity.
  - destruct e1_1;try discriminate;destruct l;try discriminate.
    destruct(Name_mem n CoreNative.binaryNames&&CoreNative.natOpStored env n).
    + apply bind_ok in hr as[w[hw hr]];destruct(CoreLiterals.rawNatLit w)as[na|];[|discriminate].
      apply bind_ok in hr as[w'[hw' hr]];destruct(CoreLiterals.rawNatLit w')as[nb|];[|discriminate].
      inversion hr;destruct(SourceNative.result_closed n na nb v H0)as[hf hb];apply SourceConstants.closed_frame;assumption.
    + destruct(Name_mem n CoreNative.natOpWfNames&&CoreLiterals.natLitSupported env);[|discriminate].
      apply bind_ok in hr as[w[hw hr]];destruct(CoreLiterals.rawNatLit w);[|discriminate].
      apply bind_ok in hr as[w'[hw' hr]];destruct(CoreLiterals.rawNatLit w');discriminate.
Qed.
Theorem delta:forall env,SourceScopes.Scoped env ->forall d e v,
  Frame d e ->CoreReduction.unfoldDefinition env e=Some v ->Frame d v.
Proof.
  intros env scopes d e v he hr;unfold CoreReduction.unfoldDefinition in hr.
  destruct(getAppFn e);try discriminate;destruct(Env_find env n)as[ci|]eqn:hfind;[|discriminate].
  destruct ci as[cv|cv value hint|cv|cv caps|cv np nf|cv mi rp rs];try discriminate;destruct(length l=?length(cv_lparams cv));[|discriminate].
  inversion hr;subst;apply SourceSpines.frame;split;[|apply CachedIotaLists.args_frame;exact he].
  destruct(SourceScopes.definition_scope env scopes n cv value hint hfind)as[_[hf hb]].
  apply CachedStoredFrames.closed_levels;assumption.
Qed.
End CachedNormalFrames.
Print Assumptions CachedNormalFrames.native.
Print Assumptions CachedNormalFrames.delta.

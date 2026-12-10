"""Pure template binding, not a launcher. No file or process operations.

Root must authenticate all supplied descriptors, finish scheduling/resource
checks, freeze a concrete successor and verify exact loader bytes separately.
"""
from pathlib import PurePosixPath
import re

def require(value,message):
    if not value:raise ValueError(message)

def path(value):
    require(type(value)is str and value.startswith('/') and str(PurePosixPath(value))==value and
            '..'not in PurePosixPath(value).parts,'canonical lexical absolute path')
    return value

def digest(value):
    require(type(value)is str and re.fullmatch('[0-9a-f]{64}',value)is not None,'SHA256 required')
    return value

def descriptor(value):
    require(type(value)is dict and set(value)=={'path','sha256'},'closed descriptor')
    path(value['path']);digest(value['sha256']);return value

def instantiate(recipe, bindings):
    require(type(bindings)is dict and set(bindings)=={'root_activation','root_recovery_certificate',
            'root_source_review','independent_recovery_review','producer_result','producer_ledger',
            'ordered_receipt_refs','late_bound_input_pins'},'exact late-binding fields')
    require(recipe['schema']=='hol_remaining100_completed_audit_launch_recipe_v3'and
            recipe['execution_authorization']is False and recipe['launchable']is False,'inert recipe required')
    fixed=recipe['fixed_input_pins_except_recipe'];require(type(fixed)is dict,'fixed source map')
    late=bindings['late_bound_input_pins'];require(type(late)is dict and bool(late),'late input map')
    merged={}
    for mapping in (fixed,late):
        for p,h in mapping.items():
            path(p);digest(h)
            require(p not in merged or merged[p]==h,'conflicting fixed/late source pin')
            merged[p]=h
    require(recipe['recipe_path'] in merged, 'recipe self descriptor must be supplied after source freeze')
    for key in ('root_activation','root_recovery_certificate','root_source_review','independent_recovery_review',
                'producer_result','producer_ledger'):
        ref=descriptor(bindings[key]);require(merged.get(ref['path'])==ref['sha256'],'late descriptor missing from inputs')
    refs=bindings['ordered_receipt_refs'];require(type(refs)is list and len(refs)==106,'all106 receipt anchors required')
    require(len({descriptor(ref)['path']for ref in refs})==106,'duplicate receipt anchor')
    for ref in refs:require(merged.get(ref['path'])==ref['sha256'],'receipt omitted from input map')
    require(bindings['root_recovery_certificate']['path']==recipe['late_binding_contract']['recovery_certificate_path'],
            'wrong recovery certificate path')
    for key in ('producer_result','producer_ledger'):
        require(bindings[key]['path']==recipe['late_binding_contract'][key+'_path'],'wrong retained generation path')
    activation=bindings['root_activation']
    evidence=PurePosixPath(recipe['repository_evidence_root'])
    require(PurePosixPath(activation['path']).is_relative_to(evidence)and PurePosixPath(activation['path'])!=evidence,
            'activation outside repository evidence')
    command=[*recipe['guard_command_prefix'],'--activation',activation['path'],'--activation-sha256',activation['sha256']]
    argv=[*recipe['runner_command_prefix'],'--cwd',recipe['cwd'],'--evidence',recipe['job_evidence'],
          '--timeout','3600','--rss-gib','2','--reserve-gib','7','--lock',recipe['shared_lock']]
    for p in sorted(merged):argv.extend(['--input',p])
    for p in recipe['expected_output_paths']:argv.extend(['--output',p])
    argv.extend(['--',*command])
    return {'schema':'hol_remaining100_completed_audit_concrete_bindings_v3','command_argv':argv,
            'guard_command_argv':command,'expected_input_sha256':merged,'expected_output_paths':recipe['expected_output_paths'],
            'resource_policy':recipe['resource_policy'],'bindings':bindings,
            'source_binding_only_not_actual_preflight':True,'execution_authorization':False,'launchable':False,
            'actual_session':None,'proof_acceptance':False,'full_port_complete':False}

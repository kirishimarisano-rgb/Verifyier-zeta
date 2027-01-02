"""Names and entry points of the built-in plugins.

The command line needs these for every run, while the plugin bus itself is only imported when a plugin was
requested. Keep this module free of other imports, so that plain commands start as fast as they did in v0.1.
"""

from __future__ import annotations


class PluginConfigError(ValueError):
    """The requested plugins cannot run. Nothing is skipped silently: the command fails."""


class CasesError(ValueError):
    """The golden case file cannot be used. It never counts as an agreeing case."""


class ReviewError(ValueError):
    """The review record, key or signers file cannot be used. It never counts as an approval."""


class BuiltinPlugin:
    def __init__(self, commands: tuple[str, ...], target: str, deep: bool = False, slow: bool = False) -> None:
        self.commands = commands  # zeta commands that accept it
        self.target = target  # "module:function", imported on first use
        self.deep = deep  # part of --profile deep
        self.slow = slow  # may take minutes; has its own default time limit


# The five plugins of v0.2.
BUILTIN_PLUGINS: dict[str, BuiltinPlugin] = {
    "golden-cases": BuiltinPlugin(("audit", "lock", "build"), "zeta.contract_checks:golden_cases"),
    "frame-check": BuiltinPlugin(("audit", "lock", "verify", "build"), "zeta.contract_checks:frame_check", deep=True),
    "ambiguity-check": BuiltinPlugin(("audit", "lock", "verify", "build"), "zeta.contract_checks:ambiguity_check", deep=True),
    "boundary-guard": BuiltinPlugin(("build",), "zeta.boundary:boundary_guard"),
    "receipt": BuiltinPlugin(("build",), "zeta.receipt:receipt"),
}
# Added in v0.3/v0.4: they bring in someone or something other than Z3 and the code generator.
ASSURANCE_PLUGINS: dict[str, BuiltinPlugin] = {
    "human-review": BuiltinPlugin(("audit", "lock", "build"), "zeta.review:human_review", slow=True),
    "cross-check": BuiltinPlugin(("verify", "build"), "zeta.cross_check:cross_check", slow=True),
    "wp-cross-check": BuiltinPlugin(("verify", "build"), "zeta.wp:wp_cross_check", slow=True),
    "translation-check": BuiltinPlugin(("build",), "zeta.translation_check:translation_check", slow=True),
    "proved-rust": BuiltinPlugin(("build",), "zeta.proved_rust:proved_rust", slow=True),
}
# Execution order, whatever order the command line used. `receipt` has to stay last: it reports the results of all others.
PLUGINS: dict[str, BuiltinPlugin] = {name: {**BUILTIN_PLUGINS, **ASSURANCE_PLUGINS}[name] for name in (
    "golden-cases", "frame-check", "ambiguity-check", "human-review", "cross-check", "wp-cross-check", "boundary-guard", "proved-rust", "translation-check", "receipt")}
CONTRACT_PLUGINS = ("golden-cases", "frame-check", "ambiguity-check", "human-review")
IMPLEMENTATION_PLUGINS = ("cross-check", "wp-cross-check")  # these look at the verified implementation instead of the contract
# Code without run-time checks is only built together with everything that could find a mistake in it.
COMPANIONS = {"proved-rust": ("cross-check", "boundary-guard", "translation-check")}
PROFILES = ("fast", "deep")


def plugins_for(command: str) -> list[str]:
    return [name for name, plugin in PLUGINS.items() if command in plugin.commands]

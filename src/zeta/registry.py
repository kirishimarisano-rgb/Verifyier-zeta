"""Names and entry points of the built-in plugins.

The command line needs these for every run, while the plugin bus itself is only imported when a plugin was
requested. Keep this module free of other imports, so that plain commands start as fast as they did in v0.1.
"""

from __future__ import annotations


class PluginConfigError(ValueError):
    """The requested plugins cannot run. Nothing is skipped silently: the command fails."""


class CasesError(ValueError):
    """The golden case file cannot be used. It never counts as an agreeing case."""


class BuiltinPlugin:
    def __init__(self, commands: tuple[str, ...], target: str, deep: bool = False) -> None:
        self.commands = commands  # zeta commands that accept it
        self.target = target  # "module:function", imported on first use
        self.deep = deep  # part of --profile deep


# Registry order is execution order, whatever order the command line used. `receipt` has to stay last: it
# reports the results of all others.
BUILTIN_PLUGINS: dict[str, BuiltinPlugin] = {
    "golden-cases": BuiltinPlugin(("audit", "lock", "build"), "zeta.contract_checks:golden_cases"),
    "frame-check": BuiltinPlugin(("audit", "lock", "verify", "build"), "zeta.contract_checks:frame_check", deep=True),
    "ambiguity-check": BuiltinPlugin(("audit", "lock", "verify", "build"), "zeta.contract_checks:ambiguity_check", deep=True),
    "boundary-guard": BuiltinPlugin(("build",), "zeta.boundary:boundary_guard"),
    "receipt": BuiltinPlugin(("build",), "zeta.receipt:receipt"),
}
CONTRACT_PLUGINS = ("golden-cases", "frame-check", "ambiguity-check")
PROFILES = ("fast", "deep")


def plugins_for(command: str) -> list[str]:
    return [name for name, plugin in BUILTIN_PLUGINS.items() if command in plugin.commands]

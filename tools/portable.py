"""Keep project-owned Blender scenes portable without rewriting binary files."""
import bpy

def clear_file_browser_paths():
    # Background saves also serialize an inactive file browser in Shading.
    for screen in bpy.data.screens:
        for area in screen.areas:
            for space in area.spaces:
                if space.type=='FILE_BROWSER' and space.browse_mode=='FILES' and space.params:
                    # A short assignment alone leaves the tail of the old directory
                    # in Blender’s fixed-size byte buffer after its NUL terminator.
                    n=len(space.params.directory)
                    space.params.directory=b'/'*max(2,n)
                    space.params.directory=b'//'
